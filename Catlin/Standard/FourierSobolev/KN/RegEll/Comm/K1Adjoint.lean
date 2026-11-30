import Catlin.Standard.FourierSobolev.KN.RegEll.Comm.Base
import Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaL2
import Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaGrad

/-!
# Catlin.Standard.FourierSobolev.KN.RegEll.Comm.K1Adjoint

(K1') `tanBesselMetricAdjoint_inSmoothH1Closure`: the metric adjoint
`T* = CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ` preserves the smooth-`H¹` closure at fixed
`δ > 0`.
-/

set_option autoImplicit false

open Catlin MeasureTheory
open scoped ContDiff ENNReal Topology ComplexConjugate InnerProductSpace

namespace Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

section K1AdjointHelpers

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

private lemma gradL2NormSq_congr_ae {n p q : ℕ} {S : C83.W9.Setting n} {u₁ u₂ : PQForm n p q}
    (hu : u₁ =ᵐ[S.dVg.restrict S.Ω] u₂)
    (h₁ : ∀ i : Fin (2 * n), ∃ g, IsWeakCoordDeriv S i u₁ g) :
    gradL2NormSq S u₁ = gradL2NormSq S u₂ := by
  unfold gradL2NormSq
  refine Finset.sum_congr rfl fun i _ => ?_
  exact l2NormSq_congr_ae (partialDirWeak_congr_ae i hu (h₁ i))

private lemma sqrt_tendsto_zero {f : ℕ → ℝ} (h : Filter.Tendsto f Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k => Real.sqrt (f k)) Filter.atTop (𝓝 0) := by
  have h' := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h'
  exact h'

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
    push Not at hcon
    nlinarith [dist_nonneg (x := a k) (y := a j)]
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨A.rep, A.memL2, ?_⟩
  have hA' := ((continuous_norm.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp hA)).pow 2
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hA'
  refine hA'.congr fun k => ?_
  simp only [Function.comp_apply, norm_norm]
  rw [l2NormSq_sub_eq_norm_sq (L2G.rep_ofForm (hf k)) (Filter.EventuallyEq.rfl (f := A.rep))]

end K1AdjointHelpers

/-- (K1') The metric adjoint `T* = CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ` preserves the smooth-`H¹`
closure at fixed `δ > 0`. -/
theorem tanBesselMetricAdjoint_inSmoothH1Closure {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {u : PQForm n p q} (hu : InSmoothH1Closure S p q u) :
    InSmoothH1Closure S p q (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ u) := by
  set Tstar : PQForm n p q → PQForm n p q := CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ
  obtain ⟨hu_dom, hu_grad, φ, hφ_sm, hφ_lim⟩ := hu
  have hu_l2 : C83.W9.MemL2Form S u := (memL2Form_weakDbar_of_domQ hu_dom).1
  have hφ_dom : ∀ k, φ k ∈ C83.W9.DomQ S p q := fun k => smoothDomQ_subset_domQ hp hqn (hφ_sm k)
  have hφ_l2 : ∀ k, C83.W9.MemL2Form S (φ k) := fun k => (memL2Form_weakDbar_of_domQ (hφ_dom k)).1
  have hφ_grad : ∀ k (i : Fin (2 * n)), ∃ g, IsWeakCoordDeriv S i (φ k) g := fun k i =>
    ⟨classicalDir S i (φ k), isWeakCoordDeriv_of_smoothOnClosureW9 S i (hφ_sm k).1⟩
  let ψ : ℕ → PQForm n p q := fun k => Tstar (φ k)
  have hψ_sm : ∀ k, ψ k ∈ SmoothDomQ S p q := fun k =>
    TanBesselFixedDeltaGrad.tanBesselMetricAdjoint_mem_smoothDomQ S sys hq1 hqn hU hU_sub
      hχ_cd hχ_cs hχ_sub r hδ m hm (hφ_sm k)
  have hψ_dom : ∀ k, ψ k ∈ C83.W9.DomQ S p q := fun k => smoothDomQ_subset_domQ hp hqn (hψ_sm k)
  have hψ_mem : ∀ k, C83.W9.MemL2Form S (ψ k) ∧
      C83.W9.MemL2Form S (S.weakDbar (ψ k)) ∧ C83.W9.MemL2Form S (S.dbarStar (ψ k)) :=
    fun k => memL2Form_weakDbar_of_domQ (hψ_dom k)
  have hψ_grad : ∀ k (i : Fin (2 * n)), ∃ g, IsWeakCoordDeriv S i (ψ k) g := fun k i =>
    ⟨classicalDir S i (ψ k), isWeakCoordDeriv_of_smoothOnClosureW9 S i (hψ_sm k).1⟩
  -- Fixed-δ L² boundedness and a.e.-linearity of T*
  obtain ⟨CL, hCL0, hL2_bd, hL2_sub⟩ :=
    TanBesselFixedDelta.tanBesselMetricAdjoint_l2_package (p := p) (q := q) S sys hU hU_sub
      hχ_cd hχ_cs hχ_sub r m hm hδ
  have hTu_l2 : C83.W9.MemL2Form S (Tstar u) := (hL2_bd u hu_l2).1
  have hψ_l2_lim : Filter.Tendsto (fun k => S.l2NormSq (ψ k - Tstar u)) Filter.atTop (𝓝 0) := by
    have hupper : Filter.Tendsto
        (fun k => CL * (S.Q1Diag (φ k - u) + gradL2NormSq S (φ k - u))) Filter.atTop (𝓝 0) := by
      simpa using hφ_lim.const_mul CL
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun k => S.l2NormSq_nonneg _) (fun k => ?_)
    have hsub_ae : ψ k - Tstar u =ᵐ[S.dVg.restrict S.Ω] Tstar (φ k - u) :=
      (hL2_sub (φ k) u (hφ_l2 k) hu_l2).symm
    have hφu_l2 : C83.W9.MemL2Form S (φ k - u) :=
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub (hφ_l2 k) hu_l2
    rw [l2NormSq_congr_ae hsub_ae]
    exact (hL2_bd (φ k - u) hφu_l2).2.trans
      (mul_le_mul_of_nonneg_left
        (by linarith [l2NormSq_le_Q1Diag S (φ k - u), gradL2NormSq_nonneg S (φ k - u)]) hCL0)
  -- Fixed-δ Q₁ and gradient bounds on SmoothDomQ
  obtain ⟨CQ, hCQ0, hQ_bd⟩ :=
    TanBesselFixedDeltaGrad.tanBesselMetricAdjoint_q1_bound S sys hp hq1 hqn hU hU_sub
      hχ_cd hχ_cs hχ_sub r m hm hδ
  obtain ⟨CG, hCG0, hG_bd⟩ :=
    TanBesselFixedDeltaGrad.tanBesselMetricAdjoint_grad_bound S sys hq1 hqn hU hU_sub
      hχ_cd hχ_cs hχ_sub r m hm hδ
  let C : ℝ := CQ + CG
  have hC0 : 0 ≤ C := add_nonneg hCQ0 hCG0
  have hH1_bd : ∀ w ∈ SmoothDomQ S p q,
      S.Q1Diag (Tstar w) + gradL2NormSq S (Tstar w) ≤
        C * (S.Q1Diag w + gradL2NormSq S w) := fun w hw => by
    have h1 := hQ_bd w hw
    have h2 : gradL2NormSq S (Tstar w) ≤ CG * (S.Q1Diag w + gradL2NormSq S w) :=
      (hG_bd w hw).trans (mul_le_mul_of_nonneg_left (by linarith [l2NormSq_le_Q1Diag S w]) hCG0)
    dsimp only [C]
    linarith
  -- Cauchy property of ψ k = T* φ k in the Q₁ + ∇ graph norm
  have hcau_all : ∀ e > 0, ∃ N, ∀ k ≥ N, ∀ j ≥ N,
      S.Q1Diag (ψ k - ψ j) + gradL2NormSq S (ψ k - ψ j) < e := by
    intro e he
    have hC1 : 0 < C + 1 := by linarith
    have he' : 0 < e / (4 * (C + 1)) := div_pos he (by positivity)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hφ_lim) (e / (4 * (C + 1))) he'
    refine ⟨N, fun k hk j hj => ?_⟩
    have hφk : S.Q1Diag (φ k - u) + gradL2NormSq S (φ k - u) < e / (4 * (C + 1)) := by
      have h := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (add_nonneg (Q1Diag_nonneg S _) (gradL2NormSq_nonneg S _))] at h
      exact h
    have hφj : S.Q1Diag (φ j - u) + gradL2NormSq S (φ j - u) < e / (4 * (C + 1)) := by
      have h := hN j hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (add_nonneg (Q1Diag_nonneg S _) (gradL2NormSq_nonneg S _))] at h
      exact h
    have hφkj_sm : φ k - φ j ∈ SmoothDomQ S p q := smoothDomQ_sub (hφ_sm k) (hφ_sm j)
    have hsub_ae : ψ k - ψ j =ᵐ[S.dVg.restrict S.Ω] Tstar (φ k - φ j) :=
      (hL2_sub (φ k) (φ j) (hφ_l2 k) (hφ_l2 j)).symm
    have hψkj_dom : ψ k - ψ j ∈ C83.W9.DomQ S p q := mem_domQ_sub hq1 (hψ_dom k) (hψ_dom j)
    have hψkj_grad : ∀ i : Fin (2 * n), ∃ g, IsWeakCoordDeriv S i (ψ k - ψ j) g := fun i =>
      ⟨partialDirWeak S (ψ k) i - partialDirWeak S (ψ j) i,
        isWeakCoordDeriv_sub i (hasWeakCoordDeriv_exists i (hψ_grad k i))
          (hasWeakCoordDeriv_exists i (hψ_grad j i))⟩
    rw [Q1Diag_congr_ae hq1 hsub_ae hψkj_dom, gradL2NormSq_congr_ae hsub_ae hψkj_grad]
    have hdiff_eq : φ k - φ j = (φ k - u) - (φ j - u) :=
      (sub_sub_sub_cancel_right (φ k) (φ j) u).symm
    have hφu_dom : ∀ m', φ m' - u ∈ C83.W9.DomQ S p q := fun m' =>
      mem_domQ_sub hq1 (hφ_dom m') hu_dom
    have hφu_grad : ∀ m' (i : Fin (2 * n)), ∃ g, IsWeakCoordDeriv S i (φ m' - u) g := fun m' i =>
      ⟨partialDirWeak S (φ m') i - partialDirWeak S u i,
        isWeakCoordDeriv_sub i (hasWeakCoordDeriv_exists i (hφ_grad m' i))
          (hasWeakCoordDeriv_exists i (hu_grad i))⟩
    have htri : S.Q1Diag (φ k - φ j) + gradL2NormSq S (φ k - φ j) ≤
        2 * (S.Q1Diag (φ k - u) + gradL2NormSq S (φ k - u)) +
        2 * (S.Q1Diag (φ j - u) + gradL2NormSq S (φ j - u)) := by
      rw [hdiff_eq]
      linarith [Q1Diag_sub_le' hq1 (hφu_dom k) (hφu_dom j),
        gradL2NormSq_sub_le' (hφu_grad k) (hφu_grad j)]
    have hbd1 := hH1_bd (φ k - φ j) hφkj_sm
    have hbd2 : S.Q1Diag (φ k - φ j) + gradL2NormSq S (φ k - φ j) <
        4 * (e / (4 * (C + 1))) := by
      linarith
    have h4 : C * (4 * (e / (4 * (C + 1)))) < e := by
      have hmul : C * (4 * (e / (4 * (C + 1)))) = (C / (C + 1)) * e := by
        field_simp [hC1.ne']
      rw [hmul]
      have hlt : C / (C + 1) < 1 := (div_lt_one hC1).mpr (by linarith)
      nlinarith
    calc S.Q1Diag (Tstar (φ k - φ j)) + gradL2NormSq S (Tstar (φ k - φ j))
        ≤ C * (S.Q1Diag (φ k - φ j) + gradL2NormSq S (φ k - φ j)) := hbd1
      _ ≤ C * (4 * (e / (4 * (C + 1)))) := mul_le_mul_of_nonneg_left hbd2.le hC0
      _ < e := h4
  -- Closedness of ∂̄
  have hcau_d : ∀ e > 0, ∃ N, ∀ k ≥ N, ∀ j ≥ N,
      S.l2NormSq (S.weakDbar (ψ k) - S.weakDbar (ψ j)) < e := by
    intro e he
    obtain ⟨N, hN⟩ := hcau_all e he
    refine ⟨N, fun k hk j hj => lt_of_le_of_lt ?_ (hN k hk j hj)⟩
    rw [← l2NormSq_congr_ae (weakDbar_sub_ae (hψ_dom k).1 (hψ_dom j).1)]
    unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
    linarith [S.l2NormSq_nonneg (S.dbarStar (ψ k - ψ j)), S.l2NormSq_nonneg (ψ k - ψ j),
      gradL2NormSq_nonneg S (ψ k - ψ j)]
  obtain ⟨g, hg_l2, hg_lim⟩ := l2_cauchy_limit (fun k => (hψ_mem k).2.1) hcau_d
  have hdb : C83.W9.IsWeakDbar S (Tstar u) g :=
    isWeakDbar_tendsto (fun k => S.weakDbar_spec (hψ_dom k).1) hTu_l2 hg_l2
      (sqrt_tendsto_zero hψ_l2_lim) (sqrt_tendsto_zero hg_lim)
  -- Closedness of ∂̄*
  have hcau_s : ∀ e > 0, ∃ N, ∀ k ≥ N, ∀ j ≥ N,
      S.l2NormSq (S.dbarStar (ψ k) - S.dbarStar (ψ j)) < e := by
    intro e he
    obtain ⟨N, hN⟩ := hcau_all e he
    refine ⟨N, fun k hk j hj => lt_of_le_of_lt ?_ (hN k hk j hj)⟩
    rw [← l2NormSq_congr_ae (dbarStar_sub_ae hq1 (hψ_dom k).2 (hψ_dom j).2)]
    unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
    linarith [S.l2NormSq_nonneg (S.weakDbar (ψ k - ψ j)), S.l2NormSq_nonneg (ψ k - ψ j),
      gradL2NormSq_nonneg S (ψ k - ψ j)]
  obtain ⟨w, hw_l2, hw_lim⟩ := l2_cauchy_limit (fun k => (hψ_mem k).2.2) hcau_s
  have hds : C83.W9.IsDbarStar S (Tstar u) w :=
    isDbarStar_tendsto hq1 hqn (fun k => S.dbarStar_spec (hψ_dom k).2) hTu_l2 hw_l2
      (sqrt_tendsto_zero hψ_l2_lim) (sqrt_tendsto_zero hw_lim)
  have hTu_dom : Tstar u ∈ C83.W9.DomQ S p q := ⟨⟨g, hdb⟩, ⟨w, hds⟩⟩
  -- Closedness of weak coordinate derivatives ∂_{x_i}
  have hcau_g : ∀ i : Fin (2 * n), ∀ e > 0, ∃ N, ∀ k ≥ N, ∀ j ≥ N,
      S.l2NormSq (partialDirWeak S (ψ k) i - partialDirWeak S (ψ j) i) < e := by
    intro i e he
    obtain ⟨N, hN⟩ := hcau_all e he
    refine ⟨N, fun k hk j hj => lt_of_le_of_lt ?_ (hN k hk j hj)⟩
    rw [← l2NormSq_congr_ae (partialDirWeak_sub_ae i (hψ_grad k i) (hψ_grad j i))]
    have hsingle : S.l2NormSq (partialDirWeak S (ψ k - ψ j) i) ≤ gradL2NormSq S (ψ k - ψ j) :=
      Finset.single_le_sum (f := fun i' => S.l2NormSq (partialDirWeak S (ψ k - ψ j) i'))
        (fun i' _ => S.l2NormSq_nonneg _) (Finset.mem_univ i)
    linarith [Q1Diag_nonneg S (ψ k - ψ j)]
  have hh_ex : ∀ i : Fin (2 * n), ∃ h_i : PQForm n p q, C83.W9.MemL2Form S h_i ∧
      Filter.Tendsto (fun k => S.l2NormSq (partialDirWeak S (ψ k) i - h_i)) Filter.atTop (𝓝 0) :=
    fun i => l2_cauchy_limit (fun k => partialDirWeak_memL2 S (ψ k) i) (hcau_g i)
  choose h hh_l2 hh_lim using hh_ex
  have hh_deriv : ∀ i : Fin (2 * n), IsWeakCoordDeriv S i (Tstar u) (h i) := fun i =>
    isWeakCoordDeriv_tendsto i (fun k => hasWeakCoordDeriv_exists i (hψ_grad k i))
      hTu_l2 (hh_l2 i) (sqrt_tendsto_zero hψ_l2_lim) (sqrt_tendsto_zero (hh_lim i))
  -- Graph-norm convergence Q₁(ψ k - T* u) + ‖∇(ψ k - T* u)‖² → 0
  have hQ_lim : Filter.Tendsto (fun k => S.Q1Diag (ψ k - Tstar u)) Filter.atTop (𝓝 0) := by
    have hsum : Filter.Tendsto (fun k =>
        S.l2NormSq (S.weakDbar (ψ k) - g) + S.l2NormSq (S.dbarStar (ψ k) - w) +
          S.l2NormSq (ψ k - Tstar u)) Filter.atTop (𝓝 0) := by
      simpa using (hg_lim.add hw_lim).add hψ_l2_lim
    refine hsum.congr fun k => ?_
    unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
    have h1 : S.weakDbar (ψ k - Tstar u) =ᵐ[S.dVg.restrict S.Ω] S.weakDbar (ψ k) - g :=
      (weakDbar_sub_ae (hψ_dom k).1 hTu_dom.1).trans
        (Filter.EventuallyEq.sub Filter.EventuallyEq.rfl (weakDbar_eq_ae_of_isWeakDbar hdb))
    have h2 : S.dbarStar (ψ k - Tstar u) =ᵐ[S.dVg.restrict S.Ω] S.dbarStar (ψ k) - w :=
      (dbarStar_sub_ae hq1 (hψ_dom k).2 hTu_dom.2).trans
        (Filter.EventuallyEq.sub Filter.EventuallyEq.rfl (dbarStar_eq_ae_of_isDbarStar hds))
    rw [l2NormSq_congr_ae h1, l2NormSq_congr_ae h2]
  have hG_lim : Filter.Tendsto (fun k => gradL2NormSq S (ψ k - Tstar u)) Filter.atTop (𝓝 0) := by
    have hsum : Filter.Tendsto (fun k => ∑ i : Fin (2 * n),
        S.l2NormSq (partialDirWeak S (ψ k) i - h i)) Filter.atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ => hh_lim i
    refine hsum.congr fun k => ?_
    unfold gradL2NormSq
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : partialDirWeak S (ψ k - Tstar u) i =ᵐ[S.dVg.restrict S.Ω]
        partialDirWeak S (ψ k) i - h i :=
      (partialDirWeak_sub_ae i (hψ_grad k i) ⟨h i, hh_deriv i⟩).trans
        (Filter.EventuallyEq.sub Filter.EventuallyEq.rfl
          (partialDirWeak_eq_ae_of_isWeakCoordDeriv i (hh_deriv i)))
    exact (l2NormSq_congr_ae hi).symm
  refine ⟨hTu_dom, fun i => ⟨h i, hh_deriv i⟩, ψ, hψ_sm, ?_⟩
  simpa using hQ_lim.add hG_lim

end Catlin.Standard.FourierSobolev.KN.RegularizeElliptic
