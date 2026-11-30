import Catlin.Standard.FourierSobolev.KN.RegEll.Infra
import Catlin.Standard.FourierSobolev.KN.RegEll.Density
import Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaL2
import Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaH1

/-!
# Catlin.Standard.FourierSobolev.KN.RegEll.CommSubelliptic

Sub-goal B(i) of `pf-p10-kn-regularizeElliptic` (`pf-p10-kn-re-commSub`): the `H¹`-extended
subelliptic estimate on `T(W_η)`.

Route (applied to `T W_η`): take the smooth approximants `φ_k ∈ SmoothDomQ S p q` that
`InSmoothH1Closure` provides; `T φ_k ∈ DpqW9 S U p q` (`tanBesselReg_bounds`, part 3), so `hsub`
gives the estimate for `T φ_k` (step A); at fixed `δ`, `Q₁(T φ_k) → Q₁(T W_η)` (step B) and the
tangential norm is lower semicontinuous along `T φ_k → T W_η` in `L²` (step C).
-/

set_option autoImplicit false

open Catlin MeasureTheory
open scoped ContDiff ENNReal Topology ComplexConjugate InnerProductSpace

namespace Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

section CommSubelliptic

/-! ### `L²` and `Q₁` helpers -/

private lemma l2NormSq_sub_eq_norm_sq {n p q : ℕ} {S : C83.W9.Setting n} {x y : PQForm n p q}
    {X Y : L2G S p q} (hX : X.rep =ᵐ[S.dVg.restrict S.Ω] x) (hY : Y.rep =ᵐ[S.dVg.restrict S.Ω] y) :
    S.l2NormSq (x - y) = ‖X - Y‖ ^ 2 := by
  rw [L2G.norm_sq_eq]
  refine l2NormSq_congr_ae ?_
  filter_upwards [L2G.rep_sub X Y, hX, hY] with z h1 h2 h3
  rw [h1]
  simp only [Pi.sub_apply, h2, h3]

private lemma l2NormSq_eq_norm_sq {n p q : ℕ} {S : C83.W9.Setting n} {x : PQForm n p q}
    {X : L2G S p q} (hX : X.rep =ᵐ[S.dVg.restrict S.Ω] x) :
    S.l2NormSq x = ‖X‖ ^ 2 := by
  rw [L2G.norm_sq_eq]
  exact l2NormSq_congr_ae hX.symm

private lemma l2NormSq_sub_le' {n p q : ℕ} {S : C83.W9.Setting n} {x y : PQForm n p q}
    (hx : C83.W9.MemL2Form S x) (hy : C83.W9.MemL2Form S y) :
    S.l2NormSq (x - y) ≤ 2 * S.l2NormSq x + 2 * S.l2NormSq y := by
  rw [l2NormSq_sub_eq_norm_sq (L2G.rep_ofForm hx) (L2G.rep_ofForm hy),
    l2NormSq_eq_norm_sq (L2G.rep_ofForm hx), l2NormSq_eq_norm_sq (L2G.rep_ofForm hy)]
  have h := norm_sub_le (L2G.ofForm x hx) (L2G.ofForm y hy)
  nlinarith [norm_nonneg (L2G.ofForm x hx), norm_nonneg (L2G.ofForm y hy),
    norm_nonneg (L2G.ofForm x hx - L2G.ofForm y hy),
    sq_nonneg (‖L2G.ofForm x hx‖ - ‖L2G.ofForm y hy‖)]

private lemma Q1Diag_sub_le' {n p q : ℕ} {S : C83.W9.Setting n} (hq : 1 ≤ q)
    {u v : PQForm n p q} (hu : u ∈ C83.W9.DomQ S p q) (hv : v ∈ C83.W9.DomQ S p q) :
    S.Q1Diag (u - v) ≤ 2 * S.Q1Diag u + 2 * S.Q1Diag v := by
  obtain ⟨hu_l2, hdb_u, hds_u⟩ := memL2Form_weakDbar_of_domQ hu
  obtain ⟨hv_l2, hdb_v, hds_v⟩ := memL2Form_weakDbar_of_domQ hv
  unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
  rw [l2NormSq_congr_ae (weakDbar_sub_ae hu.1 hv.1),
    l2NormSq_congr_ae (dbarStar_sub_ae hq hu.2 hv.2)]
  linarith [l2NormSq_sub_le' hdb_u hdb_v, l2NormSq_sub_le' hds_u hds_v,
    l2NormSq_sub_le' hu_l2 hv_l2]

private lemma gradL2NormSq_sub_le' {n p q : ℕ} {S : C83.W9.Setting n} {u v : PQForm n p q}
    (hu : ∀ k : Fin (2 * n), ∃ g, IsWeakCoordDeriv S k u g)
    (hv : ∀ k : Fin (2 * n), ∃ g, IsWeakCoordDeriv S k v g) :
    gradL2NormSq S (u - v) ≤ 2 * gradL2NormSq S u + 2 * gradL2NormSq S v := by
  unfold gradL2NormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [l2NormSq_congr_ae (partialDirWeak_sub_ae k (hu k) (hv k))]
  exact l2NormSq_sub_le' (partialDirWeak_memL2 S u k) (partialDirWeak_memL2 S v k)

private lemma sqrt_tendsto_zero {f : ℕ → ℝ} (h : Filter.Tendsto f Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k => Real.sqrt (f k)) Filter.atTop (𝓝 0) := by
  have h' := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h'
  exact h'

/-- `L²` Cauchy sequences of forms converge in `L²(Ω, dV_g)`. -/
private lemma l2_cauchy_limit {n p q : ℕ} {S : C83.W9.Setting n} {f : ℕ → PQForm n p q}
    (hf : ∀ k, C83.W9.MemL2Form S (f k))
    (hcau : ∀ e > 0, ∃ N, ∀ k ≥ N, ∀ j ≥ N, S.l2NormSq (f k - f j) < e) :
    ∃ g, C83.W9.MemL2Form S g ∧
      Filter.Tendsto (fun k => S.l2NormSq (f k - g)) Filter.atTop (𝓝 0) := by
  let a : ℕ → L2G S p q := fun k => L2G.ofForm (f k) (hf k)
  have hdist : ∀ k j, dist (a k) (a j) ^ 2 = S.l2NormSq (f k - f j) := fun k j => by
    rw [dist_eq_norm, l2NormSq_sub_eq_norm_sq (L2G.rep_ofForm (hf k)) (L2G.rep_ofForm (hf j))]
  have hC : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro e he
    obtain ⟨N, hN⟩ := hcau (e ^ 2) (by positivity)
    refine ⟨N, fun k hk j hj => ?_⟩
    have h := hN k hk j hj
    rw [← hdist] at h
    by_contra hcon
    push_neg at hcon
    nlinarith [dist_nonneg (x := a k) (y := a j)]
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨A.rep, A.memL2, ?_⟩
  have hA' := ((continuous_norm.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp hA)).pow 2
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hA'
  refine hA'.congr fun k => ?_
  simp only [Function.comp_apply, norm_norm]
  rw [l2NormSq_sub_eq_norm_sq (L2G.rep_ofForm (hf k)) (Filter.EventuallyEq.rfl (f := A.rep))]

/-- `l2NormSq` is continuous along `L²`-convergent sequences. -/
private lemma l2NormSq_tendsto_of_tendsto {n p q : ℕ} {S : C83.W9.Setting n}
    {f : ℕ → PQForm n p q} {g : PQForm n p q}
    (hf : ∀ k, C83.W9.MemL2Form S (f k)) (hg : C83.W9.MemL2Form S g)
    (h : Filter.Tendsto (fun k => S.l2NormSq (f k - g)) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k => S.l2NormSq (f k)) Filter.atTop (𝓝 (S.l2NormSq g)) := by
  let a : ℕ → L2G S p q := fun k => L2G.ofForm (f k) (hf k)
  let A : L2G S p q := L2G.ofForm g hg
  have hconv : Filter.Tendsto a Filter.atTop (𝓝 A) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine (sqrt_tendsto_zero h).congr fun k => ?_
    rw [l2NormSq_sub_eq_norm_sq (L2G.rep_ofForm (hf k)) (L2G.rep_ofForm hg),
      Real.sqrt_sq (norm_nonneg _)]
  have h2 := ((continuous_norm.tendsto A).comp hconv).pow 2
  rw [l2NormSq_eq_norm_sq (L2G.rep_ofForm hg)]
  refine h2.congr fun k => ?_
  simp only [Function.comp_apply]
  rw [l2NormSq_eq_norm_sq (L2G.rep_ofForm (hf k))]

/-- Closure step: a `Q₁`-Cauchy sequence in `DomQ` converging in `L²` to `v₀` has `v₀ ∈ DomQ`
and `Q₁(v_k) → Q₁(v₀)`. -/
private lemma domQ_q1Diag_tendsto_of_cauchy {n p q : ℕ} {S : C83.W9.Setting n}
    (hq1 : 1 ≤ q) (hqn : q ≤ n) {v : ℕ → PQForm n p q} {v₀ : PQForm n p q}
    (hv : ∀ k, v k ∈ C83.W9.DomQ S p q) (hv₀ : C83.W9.MemL2Form S v₀)
    (hcau : ∀ e > 0, ∃ N, ∀ k ≥ N, ∀ j ≥ N, S.Q1Diag (v k - v j) < e)
    (hL2 : Filter.Tendsto (fun k => S.l2NormSq (v k - v₀)) Filter.atTop (𝓝 0)) :
    v₀ ∈ C83.W9.DomQ S p q ∧
      Filter.Tendsto (fun k => S.Q1Diag (v k)) Filter.atTop (𝓝 (S.Q1Diag v₀)) := by
  have hmem := fun k => memL2Form_weakDbar_of_domQ (hv k)
  have hcau_d : ∀ e > 0, ∃ N, ∀ k ≥ N, ∀ j ≥ N,
      S.l2NormSq (S.weakDbar (v k) - S.weakDbar (v j)) < e := by
    intro e he
    obtain ⟨N, hN⟩ := hcau e he
    refine ⟨N, fun k hk j hj => lt_of_le_of_lt ?_ (hN k hk j hj)⟩
    rw [← l2NormSq_congr_ae (weakDbar_sub_ae (hv k).1 (hv j).1)]
    unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
    linarith [S.l2NormSq_nonneg (S.dbarStar (v k - v j)), S.l2NormSq_nonneg (v k - v j)]
  have hcau_s : ∀ e > 0, ∃ N, ∀ k ≥ N, ∀ j ≥ N,
      S.l2NormSq (S.dbarStar (v k) - S.dbarStar (v j)) < e := by
    intro e he
    obtain ⟨N, hN⟩ := hcau e he
    refine ⟨N, fun k hk j hj => lt_of_le_of_lt ?_ (hN k hk j hj)⟩
    rw [← l2NormSq_congr_ae (dbarStar_sub_ae hq1 (hv k).2 (hv j).2)]
    unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
    linarith [S.l2NormSq_nonneg (S.weakDbar (v k - v j)), S.l2NormSq_nonneg (v k - v j)]
  obtain ⟨g, hg, hgt⟩ := l2_cauchy_limit (fun k => (hmem k).2.1) hcau_d
  obtain ⟨w, hw, hwt⟩ := l2_cauchy_limit (fun k => (hmem k).2.2) hcau_s
  have hdb : C83.W9.IsWeakDbar S v₀ g :=
    isWeakDbar_tendsto (fun k => S.weakDbar_spec (hv k).1) hv₀ hg (sqrt_tendsto_zero hL2)
      (sqrt_tendsto_zero hgt)
  have hds : C83.W9.IsDbarStar S v₀ w :=
    isDbarStar_tendsto hq1 hqn (fun k => S.dbarStar_spec (hv k).2) hv₀ hw (sqrt_tendsto_zero hL2)
      (sqrt_tendsto_zero hwt)
  refine ⟨⟨⟨g, hdb⟩, ⟨w, hds⟩⟩, ?_⟩
  have hQ0 : S.Q1Diag v₀ = S.l2NormSq g + S.l2NormSq w + S.l2NormSq v₀ := by
    unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
    rw [l2NormSq_congr_ae (weakDbar_eq_ae_of_isWeakDbar hdb),
      l2NormSq_congr_ae (dbarStar_eq_ae_of_isDbarStar hds)]
  rw [hQ0]
  refine (((l2NormSq_tendsto_of_tendsto (fun k => (hmem k).2.1) hg hgt).add
    (l2NormSq_tendsto_of_tendsto (fun k => (hmem k).2.2) hw hwt)).add
    (l2NormSq_tendsto_of_tendsto (fun k => (hmem k).1) hv₀ hL2)).congr fun k => ?_
  unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
  rfl

/-! ### Fixed-`δ` properties of `T = locFormTanBessel S sys r δ m χ` -/

/-- `T` maps smooth boundary-admissible forms into `DpqW9 S U p q` (`tanBesselReg_bounds`,
part 3, with the intrinsic boundary condition converted on `bΩ ∩ U`). -/
private lemma tanBessel_dpq {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {φ : PQForm n p q} (hφ : φ ∈ SmoothDomQ S p q) :
    TangentialBesselOp.locFormTanBessel S sys r δ m χ φ ∈ C83.W9.DpqW9 S U p q :=
  (TangentialBesselOp.tanBesselReg_bounds (p := p) (q := q) S sys hU hU_sub hχ_cd
    hχ_cs hχ_sub r m hm).2.2 hδ hφ.1 hq1 hqn (fun z hz =>
      (BoundaryCoords.vanishesNormalIntrinsic_iff_vanishesNormalAt hz.1
        (sys.Uc_sub_Nhd (hU_sub hz.2)) (sys.Uc_sub_Vr (hU_sub hz.2)) _).mp (hφ.2 z hz.1))

/-- Fixed-`δ` `L²` package for `T`: `T` maps `L²(Ω, dV_g)` boundedly into itself and is linear
up to `dV_g`-null sets on `Ω`. (At fixed `δ > 0` the symbol of `Λ_tan^{r, δ, m}` is bounded,
`tanBesselReg_bounds` part 1; the frame change and the cutoff are bounded on `tsupport χ`.) -/
private lemma tanBessel_l2_package {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ u : PQForm n p q, C83.W9.MemL2Form S u →
        C83.W9.MemL2Form S (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) ∧
        S.l2NormSq (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) ≤
          C * S.l2NormSq u) ∧
      (∀ u v : PQForm n p q, C83.W9.MemL2Form S u → C83.W9.MemL2Form S v →
        TangentialBesselOp.locFormTanBessel S sys r δ m χ (u - v) =ᵐ[S.dVg.restrict S.Ω]
          TangentialBesselOp.locFormTanBessel S sys r δ m χ u -
            TangentialBesselOp.locFormTanBessel S sys r δ m χ v) :=
  Catlin.Standard.FourierSobolev.KN.TanBesselFixedDelta.locFormTanBessel_l2_package S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ

/-- Fixed-`δ` `H¹ → Q₁` bound for `T` on smooth boundary-admissible forms. (At fixed `δ > 0`,
`Λ_tan^{r, δ, m}` has bounded symbol and commutes with chart derivatives, so `T` is bounded on
`H¹`; and `Q₁ ≤ C ‖·‖_{H¹}²` on smooth forms.) -/
private lemma tanBessel_q1_bound {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ ∈ SmoothDomQ S p q,
      S.Q1Diag (TangentialBesselOp.locFormTanBessel S sys r δ m χ ψ) ≤
        C * (S.Q1Diag ψ + gradL2NormSq S ψ) :=
  Catlin.Standard.FourierSobolev.KN.TanBesselFixedDelta.locFormTanBessel_q1_bound S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ

/-- Step A: the subelliptic estimate of `hsub` on `T φ` for smooth boundary-admissible `φ`. -/
private lemma tanBessel_smooth_subelliptic {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} {ε Csub : ℝ}
    (hsub : C83.W9.SubellipticOnOpen S sys U p q ε Csub)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {φ : PQForm n p q} (hφ : φ ∈ SmoothDomQ S p q) :
    C83.W9.tangentialNormSq sys ε (TangentialBesselOp.locFormTanBessel S sys r δ m χ φ) ≤
      ENNReal.ofReal (Csub * S.Q1Diag (TangentialBesselOp.locFormTanBessel S sys r δ m χ φ)) := by
  obtain ⟨hp, hq1, hqn, _, _, hU, hU_sub, hest⟩ := hsub
  have hdpq := tanBessel_dpq S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ hφ
  rw [← classicalEnergy_eq_Q1Diag_of_smoothDomQ hp hqn (dpqW9_subset_smoothDomQ sys hU_sub hdpq)]
  exact hest _ hdpq

/-- Step B: at fixed `δ > 0`, `T = locFormTanBessel S sys r δ m χ` is continuous from the
`H¹`-graph norm (`Q₁ + ‖∇·‖²`) to `Q₁`, along smooth approximants of an `H¹`-closure form `W`
(in particular `T W ∈ DomQ S p q`). -/
private lemma tanBessel_q1Diag_tendsto {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {W : PQForm n p q} (hW : InSmoothH1Closure S p q W)
    {φ : ℕ → PQForm n p q} (hφ : ∀ k, φ k ∈ SmoothDomQ S p q)
    (hφW : Filter.Tendsto (fun k => S.Q1Diag (φ k - W) + gradL2NormSq S (φ k - W))
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k => S.Q1Diag (TangentialBesselOp.locFormTanBessel S sys r δ m χ (φ k)))
      Filter.atTop (𝓝 (S.Q1Diag (TangentialBesselOp.locFormTanBessel S sys r δ m χ W))) := by
  obtain ⟨CL, hCL0, hL2mem, hL2lin⟩ :=
    tanBessel_l2_package (p := p) (q := q) S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ
  obtain ⟨CQ, hCQ0, hCQ⟩ :=
    tanBessel_q1_bound S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ
  have hWdom := hW.1
  have hWL2 : C83.W9.MemL2Form S W := (memL2Form_weakDbar_of_domQ hWdom).1
  have hφdom : ∀ k, φ k ∈ C83.W9.DomQ S p q := fun k => smoothDomQ_subset_domQ hp hqn (hφ k)
  have hφL2 : ∀ k, C83.W9.MemL2Form S (φ k) := fun k => (memL2Form_weakDbar_of_domQ (hφdom k)).1
  have hTsm : ∀ {ψ : PQForm n p q}, ψ ∈ SmoothDomQ S p q →
      TangentialBesselOp.locFormTanBessel S sys r δ m χ ψ ∈ C83.W9.DomQ S p q := fun hψ =>
    smoothDomQ_subset_domQ hp hqn
      (dpqW9_subset_smoothDomQ sys hU_sub (tanBessel_dpq S sys hq1 hqn hU hU_sub hχ_cd hχ_cs
        hχ_sub r m hm hδ hψ))
  have hφWd : ∀ k i, ∃ g, IsWeakCoordDeriv S i (φ k - W) g := fun k i =>
    ⟨_, isWeakCoordDeriv_sub i (isWeakCoordDeriv_of_smoothOnClosureW9 S i (hφ k).1)
      (hW.2.1 i).choose_spec⟩
  have he0 : ∀ k, 0 ≤ S.Q1Diag (φ k - W) + gradL2NormSq S (φ k - W) := fun k =>
    add_nonneg (Q1Diag_nonneg _ _) (gradL2NormSq_nonneg _ _)
  -- `Q₁`-Cauchy bound for `T φ_k`.
  have hdiff : ∀ k j,
      S.Q1Diag (TangentialBesselOp.locFormTanBessel S sys r δ m χ (φ k) -
        TangentialBesselOp.locFormTanBessel S sys r δ m χ (φ j)) ≤
      CQ * (2 * (S.Q1Diag (φ k - W) + gradL2NormSq S (φ k - W)) +
        2 * (S.Q1Diag (φ j - W) + gradL2NormSq S (φ j - W))) := by
    intro k j
    have hsm : φ k - φ j ∈ SmoothDomQ S p q := smoothDomQ_sub (hφ k) (hφ j)
    have hae := hL2lin _ _ (hφL2 k) (hφL2 j)
    rw [← Q1Diag_congr_ae hq1 hae (hTsm hsm)]
    refine (hCQ _ hsm).trans (mul_le_mul_of_nonneg_left ?_ hCQ0)
    have hsplit : φ k - φ j = (φ k - W) - (φ j - W) := by abel
    rw [hsplit]
    have h1 := Q1Diag_sub_le' hq1 (mem_domQ_sub hq1 (hφdom k) hWdom)
      (mem_domQ_sub hq1 (hφdom j) hWdom)
    have h2 := gradL2NormSq_sub_le' (hφWd k) (hφWd j)
    linarith
  have hcau : ∀ e > 0, ∃ N, ∀ k ≥ N, ∀ j ≥ N,
      S.Q1Diag (TangentialBesselOp.locFormTanBessel S sys r δ m χ (φ k) -
        TangentialBesselOp.locFormTanBessel S sys r δ m χ (φ j)) < e := by
    intro e he
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hφW) (e / (4 * (CQ + 1))) (by positivity)
    refine ⟨N, fun k hk j hj => ?_⟩
    have hk' := hN k hk
    have hj' := hN j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (he0 k)] at hk'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (he0 j)] at hj'
    refine lt_of_le_of_lt (hdiff k j) ?_
    have hpos : 0 < CQ + 1 := by linarith
    have hsum : 2 * (S.Q1Diag (φ k - W) + gradL2NormSq S (φ k - W)) +
        2 * (S.Q1Diag (φ j - W) + gradL2NormSq S (φ j - W)) < e / (CQ + 1) := by
      have : e / (CQ + 1) = 4 * (e / (4 * (CQ + 1))) := by field_simp
      rw [this]
      linarith
    calc CQ * (2 * (S.Q1Diag (φ k - W) + gradL2NormSq S (φ k - W)) +
          2 * (S.Q1Diag (φ j - W) + gradL2NormSq S (φ j - W)))
        ≤ CQ * (e / (CQ + 1)) := mul_le_mul_of_nonneg_left hsum.le hCQ0
      _ < e := by
        rw [mul_div_assoc', div_lt_iff₀ hpos]
        nlinarith
  -- `L²` convergence `T φ_k → T W`.
  have hL2 : Filter.Tendsto (fun k => S.l2NormSq
      (TangentialBesselOp.locFormTanBessel S sys r δ m χ (φ k) -
        TangentialBesselOp.locFormTanBessel S sys r δ m χ W)) Filter.atTop (𝓝 0) := by
    have hlim : Filter.Tendsto
        (fun k => CL * (S.Q1Diag (φ k - W) + gradL2NormSq S (φ k - W))) Filter.atTop (𝓝 0) := by
      simpa using hφW.const_mul CL
    refine squeeze_zero (fun k => S.l2NormSq_nonneg _) (fun k => ?_) hlim
    have hdL2 : C83.W9.MemL2Form S (φ k - W) :=
      (memL2Form_weakDbar_of_domQ (mem_domQ_sub hq1 (hφdom k) hWdom)).1
    rw [← l2NormSq_congr_ae (hL2lin _ _ (hφL2 k) hWL2)]
    refine ((hL2mem _ hdL2).2).trans (mul_le_mul_of_nonneg_left ?_ hCL0)
    have h1 := l2NormSq_le_Q1Diag S (φ k - W)
    have h2 := gradL2NormSq_nonneg S (φ k - W)
    linarith
  exact (domQ_q1Diag_tendsto_of_cauchy hq1 hqn (fun k => hTsm (hφ k)) (hL2mem W hWL2).1
    hcau hL2).2

/-- Step C1: at fixed `δ > 0`, `L²(Ω, dV_g)` convergence `u_k → u` gives `L²` convergence of the
pulled-back frame coefficients `(T u_k)~_{IJ} → (T u)~_{IJ}` on `C87.ChartSpace n`. (On
`Ψ(U_c) ∩ {t ≤ 0}`, `(T u)~_{IJ} = χ∘Ψ⁻¹ · Λ_tan^{r, δ, m} (χ u)~_{IJ}`; the multiplier is
`L²`-bounded and a.e. linear at fixed `δ`, and `u ↦ (χ u)~_{IJ}` is `L²`-bounded by the change of
variables `Ψ` on the compact set `tsupport χ ⊆ U_c`.) -/
private lemma tanBessel_tildeCoeff_tendsto {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {W : PQForm n p q} (hW : C83.W9.MemL2Form S W)
    {φ : ℕ → PQForm n p q} (hφ : ∀ k, C83.W9.MemL2Form S (φ k))
    (hφW : Filter.Tendsto (fun k => S.l2NormSq (φ k - W)) Filter.atTop (𝓝 0)) :
    (∀ (I : MultiIdx n p) (J : MultiIdx n q),
      MeasureTheory.MemLp (C83.W9.tildeCoeff sys
        (TangentialBesselOp.locFormTanBessel S sys r δ m χ W) I J) 2
        (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n))) ∧
    (∀ k (I : MultiIdx n p) (J : MultiIdx n q),
      MeasureTheory.MemLp (C83.W9.tildeCoeff sys
        (TangentialBesselOp.locFormTanBessel S sys r δ m χ (φ k)) I J) 2
        (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n))) ∧
    (∀ (I : MultiIdx n p) (J : MultiIdx n q),
      Filter.Tendsto (fun k => MeasureTheory.eLpNorm
        (C83.W9.tildeCoeff sys (TangentialBesselOp.locFormTanBessel S sys r δ m χ (φ k)) I J -
          C83.W9.tildeCoeff sys (TangentialBesselOp.locFormTanBessel S sys r δ m χ W) I J) 2
        (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)))
        Filter.atTop (𝓝 0)) :=
  Catlin.Standard.FourierSobolev.KN.TanBesselFixedDelta.locFormTanBessel_tildeCoeff_tendsto S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ hW hφ hφW

/-- Step C2: lower semicontinuity of the tangential norm `|||·|||_s²` under `L²` convergence of all
pulled-back frame coefficients, in the form "bounded by a convergent sequence implies bounded by
its limit". (Each `|||f|||_s² = ∫_{t ≤ 0} ∫ (1 + |ξ'|²)^s |f̂(ξ', t)|² dξ' dt` is lower
semicontinuous on `L²(ℝ^{2n})` by Plancherel on slices and Fatou.) -/
private lemma tangentialNormSq_le_of_tendsto_coeff {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (s : ℝ) {u : ℕ → PQForm n p q} {u₀ : PQForm n p q}
    (hmem : ∀ k (I : MultiIdx n p) (J : MultiIdx n q),
      MeasureTheory.MemLp (C83.W9.tildeCoeff sys (u k) I J) 2
        (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)))
    (hmem₀ : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      MeasureTheory.MemLp (C83.W9.tildeCoeff sys u₀ I J) 2
        (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)))
    (hconv : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      Filter.Tendsto (fun k => MeasureTheory.eLpNorm
        (C83.W9.tildeCoeff sys (u k) I J - C83.W9.tildeCoeff sys u₀ I J) 2
        (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)))
        Filter.atTop (𝓝 0))
    {b : ℕ → ℝ≥0∞} {b₀ : ℝ≥0∞}
    (hb : ∀ k, C83.W9.tangentialNormSq sys s (u k) ≤ b k)
    (hbt : Filter.Tendsto b Filter.atTop (𝓝 b₀)) :
    C83.W9.tangentialNormSq sys s u₀ ≤ b₀ :=
  Catlin.Standard.FourierSobolev.KN.TanBesselFixedDelta.tangentialNormSq_le_of_tendsto_coeff sys s hmem hmem₀ hconv hb hbt

/-- Step C: at fixed `δ > 0`, lower semicontinuity of `|||T ·|||_ε²` along `L²`-convergent
sequences, in the form "bounded by a convergent sequence implies bounded by its limit". -/
private lemma tanBessel_tangentialNormSq_le_of_tendsto {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (s r : ℝ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {W : PQForm n p q} (hW : C83.W9.MemL2Form S W)
    {φ : ℕ → PQForm n p q} (hφ : ∀ k, C83.W9.MemL2Form S (φ k))
    (hφW : Filter.Tendsto (fun k => S.l2NormSq (φ k - W)) Filter.atTop (𝓝 0))
    {b : ℕ → ℝ≥0∞} {b₀ : ℝ≥0∞}
    (hb : ∀ k, C83.W9.tangentialNormSq sys s
      (TangentialBesselOp.locFormTanBessel S sys r δ m χ (φ k)) ≤ b k)
    (hbt : Filter.Tendsto b Filter.atTop (𝓝 b₀)) :
    C83.W9.tangentialNormSq sys s (TangentialBesselOp.locFormTanBessel S sys r δ m χ W) ≤ b₀ := by
  obtain ⟨hmem₀, hmem, hconv⟩ :=
    tanBessel_tildeCoeff_tendsto S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ hW hφ hφW
  exact tangentialNormSq_le_of_tendsto_coeff sys s hmem hmem₀ hconv hb hbt

/-- [sub-goal B(i)] `H¹`-extended subelliptic estimate on `T(W_η)`,
`T = locFormTanBessel S sys r δ m χ`, for the elliptic-regularized solutions, for all `δ > 0` and
`η ∈ (0, 1]` (first conjunct of the commutator clause of `elliptic_reg_approx`). Route: smooth-density
(density `smoothDomQ_dense_core`, cutoff into `DpqW9 S U p q`, the estimate of `hsub`, Leibniz cutoff
bound), applied to `T(W_η)`. -/
theorem elliptic_reg_subelliptic {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} {ε Csub : ℝ}
    (hsub : C83.W9.SubellipticOnOpen S sys U p q ε Csub) (hε1 : ε ≤ 1)
    {α : PQForm n p q} (hα : C83.W9.MemL2Form S α) (W_reg : ℝ → PQForm n p q)
    (hW_reg : ∀ {η : ℝ}, 0 < η → η ≤ 1 →
      InSmoothH1Closure S p q (W_reg η) ∧
      ∀ φ, InSmoothH1Closure S p q φ →
        S.Q1 (W_reg η) φ + (η : ℂ) * gradL2Inner S (W_reg η) φ = S.l2Inner α φ) :
      (∀ (χ χ₁ : Cn n → ℝ),
        ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
        ContDiff ℝ ∞ χ₁ → HasCompactSupport χ₁ → tsupport χ₁ ⊆ U →
        (∀ z ∈ tsupport χ, χ₁ z = 1) →
        ∀ {r_prev r : ℝ} (m : ℕ), 0 ≤ r_prev → r_prev ≤ r → r ≤ r_prev + ε / 2 →
          r + 2 ≤ (2 * m : ℝ) →
          ∀ {η δ : ℝ}, 0 < η → η ≤ 1 → 0 < δ →
            let T := TangentialBesselOp.locFormTanBessel S sys r δ m χ
            C83.W9.tangentialNormSq sys ε (T (W_reg η)) ≤
              ENNReal.ofReal (Csub * S.Q1Diag (T (W_reg η)))) := by
  intro χ _ hχ_cd hχ_cs hχ_sub _ _ _ _ r_prev r m _ _ _ hm η δ hη0 hη1 hδ
  intro T
  have hsub' := hsub
  obtain ⟨hp, hq1, hqn, _, _, hU, hU_sub, _⟩ := hsub'
  have hW := (hW_reg hη0 hη1).1
  obtain ⟨hWdom, _, φ, hφ, hφW⟩ := hW
  -- Step A on every approximant.
  have hA : ∀ k, C83.W9.tangentialNormSq sys ε (T (φ k)) ≤
      ENNReal.ofReal (Csub * S.Q1Diag (T (φ k))) := fun k =>
    tanBessel_smooth_subelliptic S sys hsub hχ_cd hχ_cs hχ_sub r m hm hδ (hφ k)
  -- Step B.
  have hB : Filter.Tendsto (fun k => S.Q1Diag (T (φ k))) Filter.atTop
      (𝓝 (S.Q1Diag (T (W_reg η)))) :=
    tanBessel_q1Diag_tendsto S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ
      (hW_reg hη0 hη1).1 hφ hφW
  have hRHS : Filter.Tendsto (fun k => ENNReal.ofReal (Csub * S.Q1Diag (T (φ k))))
      Filter.atTop (𝓝 (ENNReal.ofReal (Csub * S.Q1Diag (T (W_reg η))))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (hB.const_mul Csub)
  -- `L²` convergence of the approximants.
  have hL2 : Filter.Tendsto (fun k => S.l2NormSq (φ k - W_reg η)) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun k => S.l2NormSq_nonneg _) (fun k => ?_) hφW
    have h1 := l2NormSq_le_Q1Diag S (φ k - W_reg η)
    have h2 := gradL2NormSq_nonneg S (φ k - W_reg η)
    linarith
  have hWL2 : C83.W9.MemL2Form S (W_reg η) := by
    obtain ⟨g, hg⟩ := hWdom.1
    exact hg.1
  have hφL2 : ∀ k, C83.W9.MemL2Form S (φ k) := fun k => by
    obtain ⟨g, hg⟩ := (smoothDomQ_subset_domQ hp hqn (hφ k)).1
    exact hg.1
  -- Step C.
  exact tanBessel_tangentialNormSq_le_of_tendsto S sys hU hU_sub hχ_cd hχ_cs hχ_sub ε r m hm hδ
    hWL2 hφL2 hL2 hA hRHS

end CommSubelliptic

end Catlin.Standard.FourierSobolev.KN.RegularizeElliptic
