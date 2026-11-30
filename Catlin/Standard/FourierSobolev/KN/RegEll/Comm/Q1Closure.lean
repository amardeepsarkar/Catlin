import Catlin.Standard.FourierSobolev.KN.RegEll.Comm.K1
import Catlin.Standard.FourierSobolev.KN.RegEll.Comm.K1Adjoint
import Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaH1
import Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaL2
import Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaGrad
import Catlin.Standard.FourierSobolev.KN.TanRegEnergyFixedDelta

/-!
# Catlin.Standard.FourierSobolev.KN.RegEll.Comm.Q1Closure

(K5) `q1_tanBessel_commutator_bound_closure`: `Q₁(T u) ≤ 2 Re Q₁(u, T* T u) + C · lower` on the
smooth-`H¹` closure, uniformly in `δ > 0`. Imports (K1), (K1') for the
density argument at fixed `δ`.
-/

set_option autoImplicit false

open Catlin MeasureTheory
open scoped ContDiff ENNReal Topology ComplexConjugate InnerProductSpace

namespace Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

section Q1ClosureHelpers

/-! ### `L²`, `Q₁`, and gradient helpers -/

private lemma k5_l2NormSq_sub_eq_norm_sq {n p q : ℕ} {S : C83.W9.Setting n} {x y : PQForm n p q}
    {X Y : L2G S p q} (hX : X.rep =ᵐ[S.dVg.restrict S.Ω] x) (hY : Y.rep =ᵐ[S.dVg.restrict S.Ω] y) :
    S.l2NormSq (x - y) = ‖X - Y‖ ^ 2 := by
  rw [L2G.norm_sq_eq]
  refine l2NormSq_congr_ae ?_
  filter_upwards [L2G.rep_sub X Y, hX, hY] with z h1 h2 h3
  rw [h1]
  simp only [Pi.sub_apply, h2, h3]

private lemma k5_l2NormSq_eq_norm_sq {n p q : ℕ} {S : C83.W9.Setting n} {x : PQForm n p q}
    {X : L2G S p q} (hX : X.rep =ᵐ[S.dVg.restrict S.Ω] x) :
    S.l2NormSq x = ‖X‖ ^ 2 := by
  rw [L2G.norm_sq_eq]
  exact l2NormSq_congr_ae hX.symm

private lemma k5_sqrt_tendsto_zero {f : ℕ → ℝ} (h : Filter.Tendsto f Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k => Real.sqrt (f k)) Filter.atTop (𝓝 0) := by
  have h' := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h'
  exact h'

private lemma k5_l2_cauchy_limit {n p q : ℕ} {S : C83.W9.Setting n} {f : ℕ → PQForm n p q}
    (hf : ∀ k, C83.W9.MemL2Form S (f k))
    (hcau : ∀ e > 0, ∃ N, ∀ k ≥ N, ∀ j ≥ N, S.l2NormSq (f k - f j) < e) :
    ∃ g, C83.W9.MemL2Form S g ∧
      Filter.Tendsto (fun k => S.l2NormSq (f k - g)) Filter.atTop (𝓝 0) := by
  let a : ℕ → L2G S p q := fun k => L2G.ofForm (f k) (hf k)
  have hdist : ∀ k j, dist (a k) (a j) ^ 2 = S.l2NormSq (f k - f j) := fun k j => by
    rw [dist_eq_norm, k5_l2NormSq_sub_eq_norm_sq (L2G.rep_ofForm (hf k)) (L2G.rep_ofForm (hf j))]
  have hC : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro e he
    obtain ⟨N, hN⟩ := hcau (e ^ 2) (by positivity)
    refine ⟨N, fun k hk j hj => ?_⟩
    have h := hN k hk j hj
    rw [← hdist] at h
    by_contra hcon
    push Not at hcon
    nlinarith [dist_nonneg (x := a k) (y := a j)]
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨A.rep, A.memL2, ?_⟩
  have hA' := ((continuous_norm.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp hA)).pow 2
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hA'
  refine hA'.congr fun k => ?_
  simp only [Function.comp_apply, norm_norm]
  rw [k5_l2NormSq_sub_eq_norm_sq (L2G.rep_ofForm (hf k)) (Filter.EventuallyEq.rfl (f := A.rep))]

private lemma k5_l2NormSq_tendsto_of_tendsto {n p q : ℕ} {S : C83.W9.Setting n}
    {f : ℕ → PQForm n p q} {g : PQForm n p q}
    (hf : ∀ k, C83.W9.MemL2Form S (f k)) (hg : C83.W9.MemL2Form S g)
    (h : Filter.Tendsto (fun k => S.l2NormSq (f k - g)) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k => S.l2NormSq (f k)) Filter.atTop (𝓝 (S.l2NormSq g)) := by
  let a : ℕ → L2G S p q := fun k => L2G.ofForm (f k) (hf k)
  let A : L2G S p q := L2G.ofForm g hg
  have hnorm : Filter.Tendsto (fun k => ‖a k - A‖) Filter.atTop (𝓝 0) := by
    refine (k5_sqrt_tendsto_zero h).congr fun k => ?_
    rw [k5_l2NormSq_sub_eq_norm_sq (L2G.rep_ofForm (hf k)) (L2G.rep_ofForm hg),
      Real.sqrt_sq (norm_nonneg _)]
  have ha : Filter.Tendsto a Filter.atTop (𝓝 A) := tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  have hsq := ((continuous_norm.tendsto A).comp ha).pow 2
  rw [← k5_l2NormSq_eq_norm_sq (L2G.rep_ofForm hg)] at hsq
  refine hsq.congr fun k => ?_
  exact (k5_l2NormSq_eq_norm_sq (L2G.rep_ofForm (hf k))).symm

private lemma k5_l2NormSq_add_le {n p q : ℕ} {S : C83.W9.Setting n} {x y : PQForm n p q}
    (hx : C83.W9.MemL2Form S x) (hy : C83.W9.MemL2Form S y) :
    S.l2NormSq (x + y) ≤ 2 * S.l2NormSq x + 2 * S.l2NormSq y := by
  let X : L2G S p q := L2G.ofForm x hx
  let Y : L2G S p q := L2G.ofForm y hy
  have hxy : S.l2NormSq (x + y) = ‖X + Y‖ ^ 2 := by
    rw [L2G.norm_sq_eq]
    refine l2NormSq_congr_ae ?_
    filter_upwards [L2G.rep_add X Y, L2G.rep_ofForm hx, L2G.rep_ofForm hy] with z h1 h2 h3
    change x z + y z = (X + Y).rep z
    rw [h1]
    exact (congrArg₂ (· + ·) h2 h3).symm
  rw [hxy, k5_l2NormSq_eq_norm_sq (L2G.rep_ofForm hx), k5_l2NormSq_eq_norm_sq (L2G.rep_ofForm hy)]
  have htr := norm_add_le X Y
  nlinarith [norm_nonneg X, norm_nonneg Y, norm_nonneg (X + Y), sq_nonneg (‖X‖ - ‖Y‖)]

private lemma k5_l2NormSq_sub_comm {n p q : ℕ} {S : C83.W9.Setting n} {x y : PQForm n p q}
    (hx : C83.W9.MemL2Form S x) (hy : C83.W9.MemL2Form S y) :
    S.l2NormSq (x - y) = S.l2NormSq (y - x) := by
  rw [k5_l2NormSq_sub_eq_norm_sq (L2G.rep_ofForm hx) (L2G.rep_ofForm hy),
    k5_l2NormSq_sub_eq_norm_sq (L2G.rep_ofForm hy) (L2G.rep_ofForm hx), norm_sub_rev]

private lemma k5_l2NormSq_sub_le {n p q : ℕ} {S : C83.W9.Setting n} {x y z : PQForm n p q}
    (hx : C83.W9.MemL2Form S x) (hy : C83.W9.MemL2Form S y) (hz : C83.W9.MemL2Form S z) :
    S.l2NormSq (x - y) ≤ 2 * S.l2NormSq (x - z) + 2 * S.l2NormSq (y - z) := by
  have heq : x - y = (x - z) + (z - y) := by abel
  rw [heq]
  have h := k5_l2NormSq_add_le (W9KohnNirenberg.memL2Form_sub hx hz)
    (W9KohnNirenberg.memL2Form_sub hz hy)
  rwa [k5_l2NormSq_sub_comm hz hy] at h

private lemma k5_Q1Diag_sub_le {n p q : ℕ} {S : C83.W9.Setting n} (hq1 : 1 ≤ q)
    {u v w : PQForm n p q}
    (hu : u ∈ C83.W9.DomQ S p q) (hv : v ∈ C83.W9.DomQ S p q) (hw : w ∈ C83.W9.DomQ S p q) :
    S.Q1Diag (u - v) ≤ 2 * S.Q1Diag (u - w) + 2 * S.Q1Diag (v - w) := by
  obtain ⟨huL, hudb, huds⟩ := memL2Form_weakDbar_of_domQ hu
  obtain ⟨hvL, hvdb, hvds⟩ := memL2Form_weakDbar_of_domQ hv
  obtain ⟨hwL, hwdb, hwds⟩ := memL2Form_weakDbar_of_domQ hw
  simp only [C83.W9.Setting.Q1Diag, C83.W9.Setting.QDiag]
  rw [l2NormSq_congr_ae (weakDbar_sub_ae hu.1 hv.1),
    l2NormSq_congr_ae (dbarStar_sub_ae hq1 hu.2 hv.2),
    l2NormSq_congr_ae (weakDbar_sub_ae hu.1 hw.1),
    l2NormSq_congr_ae (dbarStar_sub_ae hq1 hu.2 hw.2),
    l2NormSq_congr_ae (weakDbar_sub_ae hv.1 hw.1),
    l2NormSq_congr_ae (dbarStar_sub_ae hq1 hv.2 hw.2)]
  have h1 := k5_l2NormSq_sub_le hudb hvdb hwdb
  have h2 := k5_l2NormSq_sub_le huds hvds hwds
  have h3 := k5_l2NormSq_sub_le huL hvL hwL
  linarith

private lemma k5_gradL2NormSq_sub_le {n p q : ℕ} {S : C83.W9.Setting n}
    {u v w : PQForm n p q}
    (hu : ∀ k : Fin (2 * n), ∃ g, IsWeakCoordDeriv S k u g)
    (hv : ∀ k : Fin (2 * n), ∃ g, IsWeakCoordDeriv S k v g)
    (hw : ∀ k : Fin (2 * n), ∃ g, IsWeakCoordDeriv S k w g) :
    gradL2NormSq S (u - v) ≤ 2 * gradL2NormSq S (u - w) + 2 * gradL2NormSq S (v - w) := by
  unfold gradL2NormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [l2NormSq_congr_ae (partialDirWeak_sub_ae k (hu k) (hv k)),
    l2NormSq_congr_ae (partialDirWeak_sub_ae k (hu k) (hw k)),
    l2NormSq_congr_ae (partialDirWeak_sub_ae k (hv k) (hw k))]
  exact k5_l2NormSq_sub_le (partialDirWeak_memL2 S u k) (partialDirWeak_memL2 S v k)
    (partialDirWeak_memL2 S w k)

private lemma k5_gradL2NormSq_congr_ae {n p q : ℕ} {S : C83.W9.Setting n}
    {u v : PQForm n p q} (huv : u =ᵐ[S.dVg.restrict S.Ω] v)
    (hu : ∀ k : Fin (2 * n), ∃ g, IsWeakCoordDeriv S k u g) :
    gradL2NormSq S u = gradL2NormSq S v := by
  unfold gradL2NormSq
  exact Finset.sum_congr rfl fun k _ => l2NormSq_congr_ae (partialDirWeak_congr_ae k huv (hu k))

/-! ### Fixed-`δ` continuity of `tanRegEnergy` -/

private lemma k5_tanRegEnergy_sqrt_le {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {χ : Cn n → ℝ} (t : ℝ) (m : ℕ) {δ : ℝ} {C : ℝ}
    (hC : ∀ u : PQForm n p q, C83.W9.MemL2Form S u →
      tanRegEnergy S sys t δ m χ u ≤ C * S.l2NormSq u)
    (hadd : ∀ u v : PQForm n p q, C83.W9.MemL2Form S u → C83.W9.MemL2Form S v →
      Real.sqrt (tanRegEnergy S sys t δ m χ (u + v)) ≤
        Real.sqrt (tanRegEnergy S sys t δ m χ u) + Real.sqrt (tanRegEnergy S sys t δ m χ v))
    {a b : PQForm n p q} (ha : C83.W9.MemL2Form S a) (hb : C83.W9.MemL2Form S b) :
    Real.sqrt (tanRegEnergy S sys t δ m χ a) ≤
      Real.sqrt (tanRegEnergy S sys t δ m χ b) + Real.sqrt (C * S.l2NormSq (a - b)) := by
  have hab := W9KohnNirenberg.memL2Form_sub ha hb
  have h := hadd b (a - b) hb hab
  rw [add_sub_cancel] at h
  have h2 : Real.sqrt (tanRegEnergy S sys t δ m χ (a - b)) ≤ Real.sqrt (C * S.l2NormSq (a - b)) :=
    Real.sqrt_le_sqrt (hC _ hab)
  linarith

private lemma k5_tanRegEnergy_congr_ae {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (t : ℝ) (m : ℕ) (ht : t ≤ (2 * m : ℝ)) {δ : ℝ} (hδ : 0 < δ)
    {x y : PQForm n p q} (hx : C83.W9.MemL2Form S x) (hy : C83.W9.MemL2Form S y)
    (hxy : x =ᵐ[S.dVg.restrict S.Ω] y) :
    tanRegEnergy S sys t δ m χ x = tanRegEnergy S sys t δ m χ y := by
  obtain ⟨C, _, hC, hadd⟩ := TanRegEnergyFixedDelta.tanRegEnergy_fixedDelta_l2 (p := p) (q := q)
    S sys hU hU_sub hχ_cd hχ_cs hχ_sub t m ht hδ
  have h0 : ∀ {a b : PQForm n p q}, a =ᵐ[S.dVg.restrict S.Ω] b → S.l2NormSq (a - b) = 0 := by
    intro a b hab
    have hae : a - b =ᵐ[S.dVg.restrict S.Ω] (0 : PQForm n p q) := by
      filter_upwards [hab] with z hz
      simp [hz]
    rw [l2NormSq_congr_ae hae]
    simp
  have h1 := k5_tanRegEnergy_sqrt_le S sys t m hC hadd hx hy
  have h2 := k5_tanRegEnergy_sqrt_le S sys t m hC hadd hy hx
  rw [h0 hxy, mul_zero, Real.sqrt_zero, add_zero] at h1
  rw [h0 hxy.symm, mul_zero, Real.sqrt_zero, add_zero] at h2
  have heq := le_antisymm h1 h2
  rw [← Real.sq_sqrt (tanRegEnergy_nonneg S sys t δ m χ x),
    ← Real.sq_sqrt (tanRegEnergy_nonneg S sys t δ m χ y), heq]

private lemma k5_tanRegEnergy_tendsto {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (t : ℝ) (m : ℕ) (ht : t ≤ (2 * m : ℝ)) {δ : ℝ} (hδ : 0 < δ)
    {f : ℕ → PQForm n p q} {g : PQForm n p q}
    (hf : ∀ k, C83.W9.MemL2Form S (f k)) (hg : C83.W9.MemL2Form S g)
    (h : Filter.Tendsto (fun k => S.l2NormSq (f k - g)) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k => tanRegEnergy S sys t δ m χ (f k)) Filter.atTop
      (𝓝 (tanRegEnergy S sys t δ m χ g)) := by
  obtain ⟨C, _, hC, hadd⟩ := TanRegEnergyFixedDelta.tanRegEnergy_fixedDelta_l2 (p := p) (q := q)
    S sys hU hU_sub hχ_cd hχ_cs hχ_sub t m ht hδ
  have hs : Filter.Tendsto (fun k => Real.sqrt (C * S.l2NormSq (f k - g))) Filter.atTop (𝓝 0) :=
    k5_sqrt_tendsto_zero (by simpa using h.const_mul C)
  have hup : ∀ k, Real.sqrt (tanRegEnergy S sys t δ m χ (f k)) ≤
      Real.sqrt (tanRegEnergy S sys t δ m χ g) + Real.sqrt (C * S.l2NormSq (f k - g)) :=
    fun k => k5_tanRegEnergy_sqrt_le S sys t m hC hadd (hf k) hg
  have hlo : ∀ k, Real.sqrt (tanRegEnergy S sys t δ m χ g) -
      Real.sqrt (C * S.l2NormSq (f k - g)) ≤ Real.sqrt (tanRegEnergy S sys t δ m χ (f k)) :=
    fun k => by
      have := k5_tanRegEnergy_sqrt_le S sys t m hC hadd hg (hf k)
      rw [← k5_l2NormSq_sub_comm (hf k) hg] at this
      linarith
  have hsq : Filter.Tendsto (fun k => Real.sqrt (tanRegEnergy S sys t δ m χ (f k))) Filter.atTop
      (𝓝 (Real.sqrt (tanRegEnergy S sys t δ m χ g))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ hlo hup
    · simpa using (tendsto_const_nhds (x := Real.sqrt (tanRegEnergy S sys t δ m χ g))).sub hs
    · simpa using (tendsto_const_nhds (x := Real.sqrt (tanRegEnergy S sys t δ m χ g))).add hs
  have h2 := hsq.pow 2
  rw [Real.sq_sqrt (tanRegEnergy_nonneg S sys t δ m χ g)] at h2
  exact h2.congr fun k => Real.sq_sqrt (tanRegEnergy_nonneg S sys t δ m χ (f k))

/-! ### Smooth-level inequality with `commLowerEnergy` -/

private lemma k5_q1_comm_smooth {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ U)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {ε r_prev r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hrp0 : 0 ≤ r_prev) (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ φ ∈ SmoothDomQ S p q,
      S.Q1Diag (TangentialBesselOp.locFormTanBessel S sys r δ m χ φ) ≤
        2 * (S.Q1 φ (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ
          (TangentialBesselOp.locFormTanBessel S sys r δ m χ φ))).re +
          C * commLowerEnergy S sys ε r_prev δ m χ₁ φ := by
  obtain ⟨C, hC_pos, hsm⟩ := CommutatorQ1.q1_tanBessel_commutator_bound S sys hp hq1 hqn hU hU_sub
    hχ_cd hχ_cs hχ_sub hχ₁_cd hχ₁_cs hχ₁_sub hχ_eq hε0 hε1 hrp0 hr_lo hr_hi m hm
  have hrp_le : r_prev ≤ (2 * m : ℝ) := by linarith
  refine ⟨C, hC_pos, fun {δ} hδ φ hφ => ?_⟩
  have hraw := hsm hδ φ hφ.1 hφ.2
  obtain ⟨hφ_dom, hdb_φ, hds_φ⟩ :=
    BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ S hp hqn hφ.1 hφ.2
  obtain ⟨_, hdb_L2, hds_L2⟩ := memL2Form_weakDbar_of_domQ hφ_dom
  have hdb_ae := weakDbar_eq_ae_of_isWeakDbar hdb_φ
  have hds_ae := dbarStar_eq_ae_of_isDbarStar hds_φ
  have hdb_cl_L2 : C83.W9.MemL2Form S (S.dbar φ) := memL2Form_congr_ae hdb_ae hdb_L2
  have hds_cl_L2 : C83.W9.MemL2Form S (S.vartheta φ) := memL2Form_congr_ae hds_ae hds_L2
  have hdb_eq : tanRegEnergy S sys r_prev δ m χ₁ (S.dbar φ) =
      tanRegDbarEnergy S sys r_prev δ m χ₁ φ :=
    k5_tanRegEnergy_congr_ae S sys hU hU_sub hχ₁_cd hχ₁_cs hχ₁_sub r_prev m hrp_le hδ
      hdb_cl_L2 hdb_L2 hdb_ae.symm
  have hds_eq : tanRegEnergy S sys r_prev δ m χ₁ (S.vartheta φ) =
      tanRegDbarStarEnergy S sys r_prev δ m χ₁ φ :=
    k5_tanRegEnergy_congr_ae S sys hU hU_sub hχ₁_cd hχ₁_cs hχ₁_sub r_prev m hrp_le hδ
      hds_cl_L2 hds_L2 hds_ae.symm
  change S.Q1Diag (TangentialBesselOp.locFormTanBessel S sys r δ m χ φ) ≤
    2 * (S.Q1 φ (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ
      (TangentialBesselOp.locFormTanBessel S sys r δ m χ φ))).re +
      C * (tanRegEnergy S sys (r_prev + ε) δ m χ₁ φ +
        tanRegEnergy S sys r_prev δ m χ₁ (S.dbar φ) +
        tanRegEnergy S sys r_prev δ m χ₁ (S.vartheta φ) + S.Q1Diag φ) at hraw
  rw [hdb_eq, hds_eq] at hraw
  exact hraw

/-! ### `Q₁`-Cauchy limit and `Re Q₁` continuity -/

private lemma k5_q1_limit_of_cauchy {n p q : ℕ} {S : C83.W9.Setting n}
    (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {v : ℕ → PQForm n p q} {v₀ : PQForm n p q}
    (hv_dom : ∀ k, v k ∈ C83.W9.DomQ S p q)
    (hv₀_mem : C83.W9.MemL2Form S v₀)
    (hv_l2 : Filter.Tendsto (fun k => S.l2NormSq (v k - v₀)) Filter.atTop (𝓝 0))
    (hv_cau : ∀ e > 0, ∃ N, ∀ k ≥ N, ∀ j ≥ N, S.Q1Diag (v k - v j) < e) :
    v₀ ∈ C83.W9.DomQ S p q ∧
      Filter.Tendsto (fun k => S.Q1Diag (v k - v₀)) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun k => S.Q1Diag (v k)) Filter.atTop (𝓝 (S.Q1Diag v₀)) := by
  have hv_mem : ∀ k, C83.W9.MemL2Form S (v k) := fun k => (memL2Form_weakDbar_of_domQ (hv_dom k)).1
  have hdb_mem : ∀ k, C83.W9.MemL2Form S (S.weakDbar (v k)) :=
    fun k => (memL2Form_weakDbar_of_domQ (hv_dom k)).2.1
  have hds_mem : ∀ k, C83.W9.MemL2Form S (S.dbarStar (v k)) :=
    fun k => (memL2Form_weakDbar_of_domQ (hv_dom k)).2.2
  have hdb_cau : ∀ e > 0, ∃ N, ∀ k ≥ N, ∀ j ≥ N,
      S.l2NormSq (S.weakDbar (v k) - S.weakDbar (v j)) < e := by
    intro e he
    obtain ⟨N, hN⟩ := hv_cau e he
    refine ⟨N, fun k hk j hj => ?_⟩
    have hq := hN k hk j hj
    rw [← l2NormSq_congr_ae (weakDbar_sub_ae (hv_dom k).1 (hv_dom j).1)]
    have hnn1 := S.l2NormSq_nonneg (S.dbarStar (v k - v j))
    have hnn2 := S.l2NormSq_nonneg (v k - v j)
    unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag at hq
    linarith
  have hds_cau : ∀ e > 0, ∃ N, ∀ k ≥ N, ∀ j ≥ N,
      S.l2NormSq (S.dbarStar (v k) - S.dbarStar (v j)) < e := by
    intro e he
    obtain ⟨N, hN⟩ := hv_cau e he
    refine ⟨N, fun k hk j hj => ?_⟩
    have hq := hN k hk j hj
    rw [← l2NormSq_congr_ae (dbarStar_sub_ae hq1 (hv_dom k).2 (hv_dom j).2)]
    have hnn1 := S.l2NormSq_nonneg (S.weakDbar (v k - v j))
    have hnn2 := S.l2NormSq_nonneg (v k - v j)
    unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag at hq
    linarith
  obtain ⟨g_db, hg_db_mem, hdb_lim⟩ := k5_l2_cauchy_limit hdb_mem hdb_cau
  obtain ⟨g_ds, hg_ds_mem, hds_lim⟩ := k5_l2_cauchy_limit hds_mem hds_cau
  have hIsDb : C83.W9.IsWeakDbar S v₀ g_db :=
    isWeakDbar_tendsto (fun k => S.weakDbar_spec (hv_dom k).1) hv₀_mem hg_db_mem
      (k5_sqrt_tendsto_zero hv_l2) (k5_sqrt_tendsto_zero hdb_lim)
  have hIsDs : C83.W9.IsDbarStar S v₀ g_ds :=
    isDbarStar_tendsto hq1 hqn (fun k => S.dbarStar_spec (hv_dom k).2) hv₀_mem hg_ds_mem
      (k5_sqrt_tendsto_zero hv_l2) (k5_sqrt_tendsto_zero hds_lim)
  have hv₀_dom : v₀ ∈ C83.W9.DomQ S p q := ⟨⟨g_db, hIsDb⟩, ⟨g_ds, hIsDs⟩⟩
  have hdb_ae := weakDbar_eq_ae_of_isWeakDbar hIsDb
  have hds_ae := dbarStar_eq_ae_of_isDbarStar hIsDs
  have hdb_diff : Filter.Tendsto (fun k => S.l2NormSq (S.weakDbar (v k) - S.weakDbar v₀))
      Filter.atTop (𝓝 0) := by
    refine hdb_lim.congr fun k => ?_
    exact l2NormSq_congr_ae (Filter.EventuallyEq.rfl.sub hdb_ae.symm)
  have hds_diff : Filter.Tendsto (fun k => S.l2NormSq (S.dbarStar (v k) - S.dbarStar v₀))
      Filter.atTop (𝓝 0) := by
    refine hds_lim.congr fun k => ?_
    exact l2NormSq_congr_ae (Filter.EventuallyEq.rfl.sub hds_ae.symm)
  have hQ1_diff : Filter.Tendsto (fun k => S.Q1Diag (v k - v₀)) Filter.atTop (𝓝 0) := by
    have hsum : Filter.Tendsto (fun k => S.l2NormSq (S.weakDbar (v k) - S.weakDbar v₀) +
        S.l2NormSq (S.dbarStar (v k) - S.dbarStar v₀) + S.l2NormSq (v k - v₀))
        Filter.atTop (𝓝 0) := by
      simpa using (hdb_diff.add hds_diff).add hv_l2
    refine hsum.congr fun k => ?_
    unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
    rw [l2NormSq_congr_ae (weakDbar_sub_ae (hv_dom k).1 hv₀_dom.1),
      l2NormSq_congr_ae (dbarStar_sub_ae hq1 (hv_dom k).2 hv₀_dom.2)]
  have hQ1_lim : Filter.Tendsto (fun k => S.Q1Diag (v k)) Filter.atTop (𝓝 (S.Q1Diag v₀)) := by
    obtain ⟨_, hdb₀_mem, hds₀_mem⟩ := memL2Form_weakDbar_of_domQ hv₀_dom
    unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
    exact ((k5_l2NormSq_tendsto_of_tendsto hdb_mem hdb₀_mem hdb_diff).add
      (k5_l2NormSq_tendsto_of_tendsto hds_mem hds₀_mem hds_diff)).add
      (k5_l2NormSq_tendsto_of_tendsto hv_mem hv₀_mem hv_l2)
  exact ⟨hv₀_dom, hQ1_diff, hQ1_lim⟩

private lemma k5_Q1_re_tendsto {n p q : ℕ} {S : C83.W9.Setting n} (hq1 : 1 ≤ q)
    {u v : ℕ → PQForm n p q} {u₀ v₀ : PQForm n p q}
    (hu : ∀ k, u k ∈ C83.W9.DomQ S p q) (hu₀ : u₀ ∈ C83.W9.DomQ S p q)
    (hv : ∀ k, v k ∈ C83.W9.DomQ S p q) (hv₀ : v₀ ∈ C83.W9.DomQ S p q)
    (hu_lim : Filter.Tendsto (fun k => S.Q1Diag (u k - u₀)) Filter.atTop (𝓝 0))
    (hv_lim : Filter.Tendsto (fun k => S.Q1Diag (v k - v₀)) Filter.atTop (𝓝 0))
    (hv_norm : Filter.Tendsto (fun k => S.Q1Diag (v k)) Filter.atTop (𝓝 (S.Q1Diag v₀))) :
    Filter.Tendsto (fun k => (S.Q1 (u k) (v k)).re) Filter.atTop (𝓝 (S.Q1 u₀ v₀).re) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbd : Filter.Tendsto (fun k =>
      Real.sqrt (S.Q1Diag (u k - u₀)) * Real.sqrt (S.Q1Diag (v k)) +
        Real.sqrt (S.Q1Diag u₀) * Real.sqrt (S.Q1Diag (v k - v₀))) Filter.atTop (𝓝 0) := by
    have h1 := (k5_sqrt_tendsto_zero hu_lim).mul ((Real.continuous_sqrt.tendsto _).comp hv_norm)
    have h2 := (k5_sqrt_tendsto_zero hv_lim).const_mul (Real.sqrt (S.Q1Diag u₀))
    simpa using h1.add h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hbd
  rw [Real.norm_eq_abs]
  have hsplit : S.Q1 (u k) (v k) - S.Q1 u₀ v₀ =
      S.Q1 (u k - u₀) (v k) + S.Q1 u₀ (v k - v₀) := by
    rw [Q1_sub_left hq1 (hu k) hu₀ (hv k), Q1_sub_right hq1 hu₀ (hv k) hv₀]
    ring
  have hre : (S.Q1 (u k) (v k)).re - (S.Q1 u₀ v₀).re =
      (S.Q1 (u k - u₀) (v k)).re + (S.Q1 u₀ (v k - v₀)).re := by
    have := congrArg Complex.re hsplit
    simpa using this
  rw [hre]
  calc |(S.Q1 (u k - u₀) (v k)).re + (S.Q1 u₀ (v k - v₀)).re|
      ≤ |(S.Q1 (u k - u₀) (v k)).re| + |(S.Q1 u₀ (v k - v₀)).re| := abs_add_le _ _
    _ ≤ Real.sqrt (S.Q1Diag (u k - u₀)) * Real.sqrt (S.Q1Diag (v k)) +
          Real.sqrt (S.Q1Diag u₀) * Real.sqrt (S.Q1Diag (v k - v₀)) :=
        add_le_add (Q1_cauchySchwarz_re (mem_domQ_sub hq1 (hu k) hu₀) (hv k))
          (Q1_cauchySchwarz_re hu₀ (mem_domQ_sub hq1 (hv k) hv₀))

end Q1ClosureHelpers

/-- (K5) `Q₁` commutator inequality on the smooth-`H¹` closure, uniformly in `δ > 0`: the extension
of `q1_tanBessel_commutator_bound` (smooth boundary-admissible forms) by density at fixed `δ`. -/
theorem q1_tanBessel_commutator_bound_closure {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ U)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {ε r_prev r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hrp0 : 0 ≤ r_prev) (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ u : PQForm n p q, InSmoothH1Closure S p q u →
      S.Q1Diag (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) ≤
        2 * (S.Q1 u (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ
          (TangentialBesselOp.locFormTanBessel S sys r δ m χ u))).re +
          C * commLowerEnergy S sys ε r_prev δ m χ₁ u := by
  obtain ⟨C, hC_pos, hsm⟩ := k5_q1_comm_smooth S sys hp hq1 hqn hU hU_sub
    hχ_cd hχ_cs hχ_sub hχ₁_cd hχ₁_cs hχ₁_sub hχ_eq hε0 hε1 hrp0 hr_lo hr_hi m hm
  have hrp_le : r_prev ≤ (2 * m : ℝ) := by linarith
  have hre_le : r_prev + ε ≤ (2 * m : ℝ) := by linarith
  refine ⟨C, hC_pos, fun {δ} hδ u hu => ?_⟩
  let T : PQForm n p q → PQForm n p q := TangentialBesselOp.locFormTanBessel S sys r δ m χ
  let Ts : PQForm n p q → PQForm n p q := CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ
  -- Unpack `InSmoothH1Closure` approximants `φ k ∈ SmoothDomQ`.
  obtain ⟨hu_dom, hu_H1, φ, hφ, hconv⟩ := hu
  have hφ_dom : ∀ k, φ k ∈ C83.W9.DomQ S p q := fun k => smoothDomQ_subset_domQ hp hqn (hφ k)
  have hφ_H1 : ∀ k (j : Fin (2 * n)), ∃ g, IsWeakCoordDeriv S j (φ k) g :=
    fun k j => ⟨_, isWeakCoordDeriv_of_smoothOnClosureW9 S j (hφ k).1⟩
  obtain ⟨huL2, hdbuL2, hdsuL2⟩ := memL2Form_weakDbar_of_domQ hu_dom
  have hφL2 : ∀ k, C83.W9.MemL2Form S (φ k) := fun k => (memL2Form_weakDbar_of_domQ (hφ_dom k)).1
  have hφdbL2 : ∀ k, C83.W9.MemL2Form S (S.weakDbar (φ k)) :=
    fun k => (memL2Form_weakDbar_of_domQ (hφ_dom k)).2.1
  have hφdsL2 : ∀ k, C83.W9.MemL2Form S (S.dbarStar (φ k)) :=
    fun k => (memL2Form_weakDbar_of_domQ (hφ_dom k)).2.2
  -- Extract individual convergence of `Q1Diag(φ k - u)` and `gradL2NormSq(φ k - u)` to `0`.
  have hconv_Q1 : Filter.Tendsto (fun k => S.Q1Diag (φ k - u)) Filter.atTop (𝓝 0) :=
    squeeze_zero (fun k => Q1Diag_nonneg S _)
      (fun k => le_add_of_nonneg_right (gradL2NormSq_nonneg S _)) hconv
  have hconv_L2 : Filter.Tendsto (fun k => S.l2NormSq (φ k - u)) Filter.atTop (𝓝 0) :=
    squeeze_zero (fun k => S.l2NormSq_nonneg _) (fun k => l2NormSq_le_Q1Diag S _) hconv_Q1
  have hconv_db : Filter.Tendsto (fun k => S.l2NormSq (S.weakDbar (φ k) - S.weakDbar u))
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun k => S.l2NormSq_nonneg _) (fun k => ?_) hconv_Q1
    rw [← l2NormSq_congr_ae (weakDbar_sub_ae (hφ_dom k).1 hu_dom.1)]
    unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
    linarith [S.l2NormSq_nonneg (S.dbarStar (φ k - u)), S.l2NormSq_nonneg (φ k - u)]
  have hconv_ds : Filter.Tendsto (fun k => S.l2NormSq (S.dbarStar (φ k) - S.dbarStar u))
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun k => S.l2NormSq_nonneg _) (fun k => ?_) hconv_Q1
    rw [← l2NormSq_congr_ae (dbarStar_sub_ae hq1 (hφ_dom k).2 hu_dom.2)]
    unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
    linarith [S.l2NormSq_nonneg (S.weakDbar (φ k - u)), S.l2NormSq_nonneg (φ k - u)]
  -- Fixed-`δ` operator packages for `T` and `T*`.
  obtain ⟨CTL2, _, hTL2_bd, hTL2_lin⟩ :=
    TanBesselFixedDelta.locFormTanBessel_l2_package (p := p) (q := q) S sys hU hU_sub
      hχ_cd hχ_cs hχ_sub r m hm hδ
  obtain ⟨CTsL2, _, hTsL2_bd, hTsL2_lin⟩ :=
    TanBesselFixedDelta.tanBesselMetricAdjoint_l2_package (p := p) (q := q) S sys hU hU_sub
      hχ_cd hχ_cs hχ_sub r m hm hδ
  obtain ⟨CTQ1, hCTQ1_nn, hTQ1_bd⟩ :=
    TanBesselFixedDelta.locFormTanBessel_q1_bound S sys hp hq1 hqn hU hU_sub
      hχ_cd hχ_cs hχ_sub r m hm hδ
  obtain ⟨CTg, hCTg_nn, hTg_bd⟩ :=
    TanBesselFixedDeltaGrad.locFormTanBessel_grad_bound S sys hq1 hqn hU hU_sub
      hχ_cd hχ_cs hχ_sub r m hm hδ
  obtain ⟨CTsQ1, hCTsQ1_nn, hTsQ1_bd⟩ :=
    TanBesselFixedDeltaGrad.tanBesselMetricAdjoint_q1_bound S sys hp hq1 hqn hU hU_sub
      hχ_cd hχ_cs hχ_sub r m hm hδ
  -- Smooth domain preservation for `T (φ k)` and `T* (T (φ k))`.
  have hTφ_sm : ∀ k, T (φ k) ∈ SmoothDomQ S p q :=
    fun k => locFormTanBessel_mem_smoothDomQ S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm
      (hφ k)
  have hTφ_dom : ∀ k, T (φ k) ∈ C83.W9.DomQ S p q :=
    fun k => smoothDomQ_subset_domQ hp hqn (hTφ_sm k)
  have hTsTφ_sm : ∀ k, Ts (T (φ k)) ∈ SmoothDomQ S p q :=
    fun k => TanBesselFixedDeltaGrad.tanBesselMetricAdjoint_mem_smoothDomQ S sys hq1 hqn hU hU_sub
      hχ_cd hχ_cs hχ_sub r hδ m hm (hTφ_sm k)
  have hTsTφ_dom : ∀ k, Ts (T (φ k)) ∈ C83.W9.DomQ S p q :=
    fun k => smoothDomQ_subset_domQ hp hqn (hTsTφ_sm k)
  -- Helper: `Q1Diag(φ k - φ j) + gradL2NormSq(φ k - φ j) → 0` for `k, j → ∞`.
  have hφ_cau : ∀ e > 0, ∃ N, ∀ k ≥ N, ∀ j ≥ N,
      S.Q1Diag (φ k - φ j) + gradL2NormSq S (φ k - φ j) < e := by
    intro e he
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv (e / 4) (by positivity)
    refine ⟨N, fun k hk j hj => ?_⟩
    have h1 := hN k hk
    have h2 := hN j hj
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (add_nonneg (Q1Diag_nonneg S _) (gradL2NormSq_nonneg S _))] at h1 h2
    have hq := k5_Q1Diag_sub_le hq1 (hφ_dom k) (hφ_dom j) hu_dom
    have hg := k5_gradL2NormSq_sub_le (hφ_H1 k) (hφ_H1 j) hu_H1
    linarith
  -- Step 1: `T (φ k) → T u` in `Q₁`, so `T u ∈ DomQ` and `Q1Diag (T (φ k)) → Q1Diag (T u)`.
  have hT_l2 : Filter.Tendsto (fun k => S.l2NormSq (T (φ k) - T u)) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun k => S.l2NormSq_nonneg _) (fun k => ?_)
      (by simpa using hconv_L2.const_mul CTL2)
    rw [← l2NormSq_congr_ae (hTL2_lin (φ k) u (hφL2 k) huL2)]
    exact (hTL2_bd _ (W9KohnNirenberg.memL2Form_sub (hφL2 k) huL2)).2
  have hT_q1_diff_le : ∀ k j,
      S.Q1Diag (T (φ k) - T (φ j)) ≤
        CTQ1 * (S.Q1Diag (φ k - φ j) + gradL2NormSq S (φ k - φ j)) := fun k j => by
    have hsub_sm := smoothDomQ_sub (hφ k) (hφ j)
    have hTsub_dom := smoothDomQ_subset_domQ hp hqn
      (locFormTanBessel_mem_smoothDomQ S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm hsub_sm)
    rw [← Q1Diag_congr_ae hq1 (hTL2_lin (φ k) (φ j) (hφL2 k) (hφL2 j)) hTsub_dom]
    exact hTQ1_bd _ hsub_sm
  have hT_cau : ∀ e > 0, ∃ N, ∀ k ≥ N, ∀ j ≥ N, S.Q1Diag (T (φ k) - T (φ j)) < e := by
    intro e he
    have hpos : 0 < CTQ1 + 1 := by linarith
    obtain ⟨N, hN⟩ := hφ_cau (e / (CTQ1 + 1)) (div_pos he hpos)
    refine ⟨N, fun k hk j hj => ?_⟩
    have h := hT_q1_diff_le k j
    have hlt := hN k hk j hj
    have hmul : CTQ1 * (S.Q1Diag (φ k - φ j) + gradL2NormSq S (φ k - φ j)) ≤
        CTQ1 * (e / (CTQ1 + 1)) :=
      mul_le_mul_of_nonneg_left hlt.le hCTQ1_nn
    have hlt2 : CTQ1 * (e / (CTQ1 + 1)) < e := by
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith
    linarith
  obtain ⟨_, _, hTQ1_lim⟩ :=
    k5_q1_limit_of_cauchy hq1 hqn hTφ_dom (hTL2_bd u huL2).1 hT_l2 hT_cau
  -- Step 2: `T* (T (φ k)) → T* (T u)` in `Q₁`.
  have hTsT_l2 : Filter.Tendsto (fun k => S.l2NormSq (Ts (T (φ k)) - Ts (T u)))
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun k => S.l2NormSq_nonneg _) (fun k => ?_)
      (by simpa using hT_l2.const_mul CTsL2)
    rw [← l2NormSq_congr_ae (hTsL2_lin (T (φ k)) (T u) (hTL2_bd _ (hφL2 k)).1 (hTL2_bd u huL2).1)]
    exact (hTsL2_bd _ (W9KohnNirenberg.memL2Form_sub (hTL2_bd _ (hφL2 k)).1 (hTL2_bd u huL2).1)).2
  have hT_grad_diff_le : ∀ k j,
      gradL2NormSq S (T (φ k) - T (φ j)) ≤
        CTg * (S.Q1Diag (φ k - φ j) + gradL2NormSq S (φ k - φ j)) := fun k j => by
    have hsub_sm := smoothDomQ_sub (hφ k) (hφ j)
    have hTsub_sm :=
      locFormTanBessel_mem_smoothDomQ S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm hsub_sm
    have hTsub_H1 : ∀ i : Fin (2 * n), ∃ g, IsWeakCoordDeriv S i (T (φ k - φ j)) g :=
      fun i => ⟨_, isWeakCoordDeriv_of_smoothOnClosureW9 S i hTsub_sm.1⟩
    rw [← k5_gradL2NormSq_congr_ae (hTL2_lin (φ k) (φ j) (hφL2 k) (hφL2 j)) hTsub_H1]
    have h1 := hTg_bd _ hsub_sm
    have h2 := l2NormSq_le_Q1Diag S (φ k - φ j)
    nlinarith
  have hTsT_cau : ∀ e > 0, ∃ N, ∀ k ≥ N, ∀ j ≥ N,
      S.Q1Diag (Ts (T (φ k)) - Ts (T (φ j))) < e := by
    intro e he
    set K : ℝ := CTsQ1 * (CTQ1 + CTg) with hKdef
    have hK_nn : 0 ≤ K := mul_nonneg hCTsQ1_nn (add_nonneg hCTQ1_nn hCTg_nn)
    have hpos : 0 < K + 1 := by linarith
    obtain ⟨N, hN⟩ := hφ_cau (e / (K + 1)) (div_pos he hpos)
    refine ⟨N, fun k hk j hj => ?_⟩
    have hTdiff_sm := smoothDomQ_sub (hTφ_sm k) (hTφ_sm j)
    have hTsdiff_dom := smoothDomQ_subset_domQ hp hqn
      (TanBesselFixedDeltaGrad.tanBesselMetricAdjoint_mem_smoothDomQ S sys hq1 hqn hU hU_sub
        hχ_cd hχ_cs hχ_sub r hδ m hm hTdiff_sm)
    have hbd1 : S.Q1Diag (Ts (T (φ k)) - Ts (T (φ j))) ≤
        CTsQ1 * (S.Q1Diag (T (φ k) - T (φ j)) + gradL2NormSq S (T (φ k) - T (φ j))) := by
      rw [← Q1Diag_congr_ae hq1
        (hTsL2_lin (T (φ k)) (T (φ j)) (hTL2_bd _ (hφL2 k)).1 (hTL2_bd _ (hφL2 j)).1) hTsdiff_dom]
      exact hTsQ1_bd _ hTdiff_sm
    have hbd2 : S.Q1Diag (T (φ k) - T (φ j)) + gradL2NormSq S (T (φ k) - T (φ j)) ≤
        (CTQ1 + CTg) * (S.Q1Diag (φ k - φ j) + gradL2NormSq S (φ k - φ j)) := by
      have h1 := hT_q1_diff_le k j
      have h2 := hT_grad_diff_le k j
      linarith
    have hlt := hN k hk j hj
    have hmul1 : S.Q1Diag (Ts (T (φ k)) - Ts (T (φ j))) ≤
        K * (S.Q1Diag (φ k - φ j) + gradL2NormSq S (φ k - φ j)) := by
      have := mul_le_mul_of_nonneg_left hbd2 hCTsQ1_nn
      linarith
    have hmul2 : K * (S.Q1Diag (φ k - φ j) + gradL2NormSq S (φ k - φ j)) ≤ K * (e / (K + 1)) :=
      mul_le_mul_of_nonneg_left hlt.le hK_nn
    have hlt2 : K * (e / (K + 1)) < e := by
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith
    linarith
  obtain ⟨hTsTu_dom, hTsT_diff, hTsT_norm⟩ :=
    k5_q1_limit_of_cauchy hq1 hqn hTsTφ_dom (hTsL2_bd _ (hTL2_bd u huL2).1).1 hTsT_l2 hTsT_cau
  -- Step 3: `Re Q₁(φ k, T* (T (φ k))) → Re Q₁(u, T* (T u))`.
  have hQ1_inner_lim : Filter.Tendsto (fun k => (S.Q1 (φ k) (Ts (T (φ k)))).re)
      Filter.atTop (𝓝 (S.Q1 u (Ts (T u))).re) :=
    k5_Q1_re_tendsto hq1 hφ_dom hu_dom hTsTφ_dom hTsTu_dom hconv_Q1 hTsT_diff hTsT_norm
  -- Step 4: `commLowerEnergy (φ k) → commLowerEnergy u`.
  have hφ_Q1_lim : Filter.Tendsto (fun k => S.Q1Diag (φ k)) Filter.atTop (𝓝 (S.Q1Diag u)) := by
    unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
    exact ((k5_l2NormSq_tendsto_of_tendsto hφdbL2 hdbuL2 hconv_db).add
      (k5_l2NormSq_tendsto_of_tendsto hφdsL2 hdsuL2 hconv_ds)).add
      (k5_l2NormSq_tendsto_of_tendsto hφL2 huL2 hconv_L2)
  have hE_lim : Filter.Tendsto (fun k => commLowerEnergy S sys ε r_prev δ m χ₁ (φ k))
      Filter.atTop (𝓝 (commLowerEnergy S sys ε r_prev δ m χ₁ u)) := by
    unfold commLowerEnergy tanRegDbarEnergy tanRegDbarStarEnergy
    exact (((k5_tanRegEnergy_tendsto S sys hU hU_sub hχ₁_cd hχ₁_cs hχ₁_sub (r_prev + ε) m hre_le
      hδ hφL2 huL2 hconv_L2).add
      (k5_tanRegEnergy_tendsto S sys hU hU_sub hχ₁_cd hχ₁_cs hχ₁_sub r_prev m hrp_le hδ
        hφdbL2 hdbuL2 hconv_db)).add
      (k5_tanRegEnergy_tendsto S sys hU hU_sub hχ₁_cd hχ₁_cs hχ₁_sub r_prev m hrp_le hδ
        hφdsL2 hdsuL2 hconv_ds)).add hφ_Q1_lim
  -- Step 5: Pass to the limit in the smooth inequality.
  have hRHS_lim : Filter.Tendsto (fun k =>
      2 * (S.Q1 (φ k) (Ts (T (φ k)))).re + C * commLowerEnergy S sys ε r_prev δ m χ₁ (φ k))
      Filter.atTop
      (𝓝 (2 * (S.Q1 u (Ts (T u))).re + C * commLowerEnergy S sys ε r_prev δ m χ₁ u)) :=
    (hQ1_inner_lim.const_mul 2).add (hE_lim.const_mul C)
  exact le_of_tendsto_of_tendsto' hTQ1_lim hRHS_lim fun k => hsm hδ (φ k) (hφ k)

end Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

