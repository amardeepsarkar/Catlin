import Catlin.Standard.FourierSobolev.KN.RegEll.Comm.Base
import Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaL2
import Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaH1
import Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaGrad

/-!
# Catlin.Standard.FourierSobolev.KN.RegEll.Comm.K1

(K1) `locFormTanBessel_inSmoothH1Closure`: `T = locFormTanBessel S sys r δ m χ` preserves the
smooth-`H¹` closure at fixed `δ > 0`.
-/

set_option autoImplicit false

open Catlin MeasureTheory
open scoped ContDiff ENNReal Topology ComplexConjugate InnerProductSpace

namespace Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

private lemma l2NormSq_sub_le {n p q : ℕ} {S : C83.W9.Setting n}
    {u v : PQForm n p q} (hu : C83.W9.MemL2Form S u) (hv : C83.W9.MemL2Form S v) :
    S.l2NormSq (u - v) ≤ 2 * S.l2NormSq u + 2 * S.l2NormSq v := by
  let x := L2G.ofForm u hu
  let y := L2G.ofForm v hv
  have hsub : (x - y).rep =ᵐ[S.dVg.restrict S.Ω] u - v :=
    (L2G.rep_sub x y).trans ((L2G.rep_ofForm hu).sub (L2G.rep_ofForm hv))
  have h1 : S.l2NormSq (u - v) = ‖x - y‖ ^ 2 := by
    rw [l2NormSq_congr_ae hsub.symm, ← L2G.norm_sq_eq (x - y)]
  have h2 : ‖x‖ ^ 2 = S.l2NormSq u := by
    rw [L2G.norm_sq_eq x, l2NormSq_congr_ae (L2G.rep_ofForm hu)]
  have h3 : ‖y‖ ^ 2 = S.l2NormSq v := by
    rw [L2G.norm_sq_eq y, l2NormSq_congr_ae (L2G.rep_ofForm hv)]
  have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
  rw [h1, ← h2, ← h3]
  nlinarith [norm_nonneg (x - y), norm_nonneg x, norm_nonneg y, sq_nonneg (‖x‖ - ‖y‖)]

private lemma Q1Diag_sub_le {n p q : ℕ} {S : C83.W9.Setting n} (hq : 1 ≤ q)
    {u v : PQForm n p q} (hu : u ∈ C83.W9.DomQ S p q) (hv : v ∈ C83.W9.DomQ S p q) :
    S.Q1Diag (u - v) ≤ 2 * S.Q1Diag u + 2 * S.Q1Diag v := by
  obtain ⟨hu_l2, hdb_u, hds_u⟩ := memL2Form_weakDbar_of_domQ hu
  obtain ⟨hv_l2, hdb_v, hds_v⟩ := memL2Form_weakDbar_of_domQ hv
  unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
  rw [l2NormSq_congr_ae (weakDbar_sub_ae hu.1 hv.1),
    l2NormSq_congr_ae (dbarStar_sub_ae hq hu.2 hv.2)]
  have h1 := l2NormSq_sub_le hdb_u hdb_v
  have h2 := l2NormSq_sub_le hds_u hds_v
  have h3 := l2NormSq_sub_le hu_l2 hv_l2
  linarith

private lemma gradL2NormSq_sub_le {n p q : ℕ} {S : C83.W9.Setting n}
    {u v : PQForm n p q}
    (hu : ∀ k : Fin (2 * n), ∃ g, IsWeakCoordDeriv S k u g)
    (hv : ∀ k : Fin (2 * n), ∃ g, IsWeakCoordDeriv S k v g) :
    gradL2NormSq S (u - v) ≤ 2 * gradL2NormSq S u + 2 * gradL2NormSq S v := by
  unfold gradL2NormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [l2NormSq_congr_ae (partialDirWeak_sub_ae k (hu k) (hv k))]
  exact l2NormSq_sub_le (partialDirWeak_memL2 S u k) (partialDirWeak_memL2 S v k)

private lemma gradL2NormSq_congr_ae {n p q : ℕ} {S : C83.W9.Setting n}
    {u₁ u₂ : PQForm n p q} (hu : u₁ =ᵐ[S.dVg.restrict S.Ω] u₂)
    (h₁ : ∀ k : Fin (2 * n), ∃ g, IsWeakCoordDeriv S k u₁ g) :
    gradL2NormSq S u₁ = gradL2NormSq S u₂ := by
  unfold gradL2NormSq
  exact Finset.sum_congr rfl fun k _ => l2NormSq_congr_ae (partialDirWeak_congr_ae k hu (h₁ k))

private lemma exists_l2Limit_of_cauchy_bound {n p q : ℕ} (S : C83.W9.Setting n)
    (f : ℕ → PQForm n p q) (hf : ∀ j, C83.W9.MemL2Form S (f j))
    (E : ℕ → ℝ) (hE : Filter.Tendsto E Filter.atTop (𝓝 0))
    (C : ℝ) (hC : 0 ≤ C)
    (hbd : ∀ i j, S.l2NormSq (f i - f j) ≤ C * (E i + E j)) :
    ∃ g : PQForm n p q, C83.W9.MemL2Form S g ∧
      Filter.Tendsto (fun j => S.l2Norm (f j - g)) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun j => S.l2NormSq (f j - g)) Filter.atTop (𝓝 0) := by
  let x : ℕ → L2G S p q := fun j => L2G.ofForm (f j) (hf j)
  have hx_cauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hC1 : 0 < C + 1 := by linarith
    have hη : 0 < ε ^ 2 / (2 * (C + 1)) := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hE (ε ^ 2 / (2 * (C + 1))) hη
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    have hsub : (x i - x j).rep =ᵐ[S.dVg.restrict S.Ω] f i - f j :=
      (L2G.rep_sub (x i) (x j)).trans ((L2G.rep_ofForm (hf i)).sub (L2G.rep_ofForm (hf j)))
    have hnorm_sq : ‖x i - x j‖ ^ 2 = S.l2NormSq (f i - f j) := by
      rw [L2G.norm_sq_eq (x i - x j), l2NormSq_congr_ae hsub]
    have hEi : |E i| < ε ^ 2 / (2 * (C + 1)) := by simpa [Real.dist_eq] using hN i hi
    have hEj : |E j| < ε ^ 2 / (2 * (C + 1)) := by simpa [Real.dist_eq] using hN j hj
    have hsq_lt : ‖x i - x j‖ ^ 2 < ε ^ 2 := by
      calc ‖x i - x j‖ ^ 2 = S.l2NormSq (f i - f j) := hnorm_sq
        _ ≤ C * (E i + E j) := hbd i j
        _ ≤ C * (|E i| + |E j|) :=
            mul_le_mul_of_nonneg_left (add_le_add (le_abs_self _) (le_abs_self _)) hC
        _ ≤ (C + 1) * (|E i| + |E j|) :=
            mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (abs_nonneg _) (abs_nonneg _))
        _ < (C + 1) * (ε ^ 2 / (2 * (C + 1)) + ε ^ 2 / (2 * (C + 1))) :=
            mul_lt_mul_of_pos_left (add_lt_add hEi hEj) hC1
        _ = ε ^ 2 := by field_simp [hC1.ne']; ring
    nlinarith [norm_nonneg (x i - x j)]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  refine ⟨y.rep, y.memL2, ?_, ?_⟩
  · have hdist : Filter.Tendsto (fun j => dist (x j) y) Filter.atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hy
    refine hdist.congr fun j => ?_
    rw [dist_eq_norm, L2G.norm_eq (x j - y)]
    have hsub : (x j - y).rep =ᵐ[S.dVg.restrict S.Ω] f j - y.rep :=
      (L2G.rep_sub (x j) y).trans ((L2G.rep_ofForm (hf j)).sub Filter.EventuallyEq.rfl)
    exact l2Norm_congr_ae hsub
  · have hdist : Filter.Tendsto (fun j => dist (x j) y) Filter.atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hy
    have hsq := hdist.pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsq
    refine hsq.congr fun j => ?_
    rw [dist_eq_norm, L2G.norm_sq_eq (x j - y)]
    have hsub : (x j - y).rep =ᵐ[S.dVg.restrict S.Ω] f j - y.rep :=
      (L2G.rep_sub (x j) y).trans ((L2G.rep_ofForm (hf j)).sub Filter.EventuallyEq.rfl)
    exact l2NormSq_congr_ae hsub

/-- (K1) `T = locFormTanBessel S sys r δ m χ` preserves the smooth-`H¹` closure (in particular
`DomQ`) at fixed `δ > 0`. -/
theorem locFormTanBessel_inSmoothH1Closure {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {u : PQForm n p q} (hu : InSmoothH1Closure S p q u) :
    InSmoothH1Closure S p q (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) := by
  let T : PQForm n p q → PQForm n p q := TangentialBesselOp.locFormTanBessel S sys r δ m χ
  obtain ⟨hu_domQ, hu_grad, φ, hφ_sm, hφ_lim⟩ := hu
  have hu_l2 : C83.W9.MemL2Form S u := memL2Form_of_inSmoothH1Closure ⟨hu_domQ, hu_grad, φ, hφ_sm, hφ_lim⟩
  have hφ_domQ : ∀ j, φ j ∈ C83.W9.DomQ S p q := fun j =>
    smoothDomQ_subset_domQ hp hqn (hφ_sm j)
  have hφ_l2 : ∀ j, C83.W9.MemL2Form S (φ j) := fun j =>
    (memL2Form_weakDbar_of_domQ (hφ_domQ j)).1
  have hφ_grad : ∀ j (k : Fin (2 * n)), ∃ g, IsWeakCoordDeriv S k (φ j) g := fun j k =>
    ⟨_, isWeakCoordDeriv_of_smoothOnClosureW9 S k (hφ_sm j).1⟩
  have hTφ_sm : ∀ j, T (φ j) ∈ SmoothDomQ S p q := fun j =>
    locFormTanBessel_mem_smoothDomQ S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm (hφ_sm j)
  have hTφ_domQ : ∀ j, T (φ j) ∈ C83.W9.DomQ S p q := fun j =>
    smoothDomQ_subset_domQ hp hqn (hTφ_sm j)
  have hTφ_grad : ∀ j (k : Fin (2 * n)), ∃ g, IsWeakCoordDeriv S k (T (φ j)) g := fun j k =>
    ⟨_, isWeakCoordDeriv_of_smoothOnClosureW9 S k (hTφ_sm j).1⟩
  -- Fixed-δ L², Q₁, and gradient bounds for T
  obtain ⟨CL2, hCL2_nn, hTL2_bd, hTL2_sub⟩ :=
    TanBesselFixedDelta.locFormTanBessel_l2_package (p := p) (q := q)
      S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ
  obtain ⟨CQ1, hCQ1_nn, hTQ1_bd⟩ :=
    TanBesselFixedDelta.locFormTanBessel_q1_bound
      S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ
  obtain ⟨CG, hCG_nn, hTG_bd⟩ :=
    TanBesselFixedDeltaGrad.locFormTanBessel_grad_bound (p := p) (q := q)
      S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ
  have hTu_l2 : C83.W9.MemL2Form S (T u) := (hTL2_bd u hu_l2).1
  -- Convergence T (φ j) → T u in L²
  let E : ℕ → ℝ := fun j => S.Q1Diag (φ j - u) + gradL2NormSq S (φ j - u)
  have hφ_l2_lim : Filter.Tendsto (fun j => S.l2NormSq (φ j - u)) Filter.atTop (𝓝 0) :=
    squeeze_zero (fun j => S.l2NormSq_nonneg _)
      (fun j => by linarith [l2NormSq_le_Q1Diag S (φ j - u), gradL2NormSq_nonneg S (φ j - u)])
      hφ_lim
  have hTφ_l2sq_lim : Filter.Tendsto (fun j => S.l2NormSq (T (φ j) - T u)) Filter.atTop (𝓝 0) := by
    have h0 : Filter.Tendsto (fun j => CL2 * S.l2NormSq (φ j - u)) Filter.atTop (𝓝 0) := by
      simpa using hφ_l2_lim.const_mul CL2
    refine squeeze_zero (fun j => S.l2NormSq_nonneg _) (fun j => ?_) h0
    rw [← l2NormSq_congr_ae (hTL2_sub (φ j) u (hφ_l2 j) hu_l2)]
    exact (hTL2_bd (φ j - u)
      (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub (hφ_l2 j) hu_l2)).2
  have hTφ_l2norm_lim : Filter.Tendsto (fun j => S.l2Norm (T (φ j) - T u)) Filter.atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hTφ_l2sq_lim
    simpa [C83.W9.Setting.l2Norm, Function.comp_def] using h
  -- Cauchy bounds on differences T (φ i) - T (φ j)
  have hφ_diff_bd : ∀ i j,
      S.Q1Diag (φ i - φ j) + gradL2NormSq S (φ i - φ j) ≤ 2 * (E i + E j) := by
    intro i j
    have heq : φ i - φ j = (φ i - u) - (φ j - u) := by abel
    rw [heq]
    have hq1_le := Q1Diag_sub_le hq1 (mem_domQ_sub hq1 (hφ_domQ i) hu_domQ)
      (mem_domQ_sub hq1 (hφ_domQ j) hu_domQ)
    have hgr_le := gradL2NormSq_sub_le
      (fun k => ⟨_, isWeakCoordDeriv_sub k (hasWeakCoordDeriv_exists k (hφ_grad i k))
        (hasWeakCoordDeriv_exists k (hu_grad k))⟩)
      (fun k => ⟨_, isWeakCoordDeriv_sub k (hasWeakCoordDeriv_exists k (hφ_grad j k))
        (hasWeakCoordDeriv_exists k (hu_grad k))⟩)
    dsimp only [E]
    linarith
  have hTQ1_diff : ∀ i j, S.Q1Diag (T (φ i) - T (φ j)) ≤ (2 * CQ1) * (E i + E j) := by
    intro i j
    have hae : T (φ i - φ j) =ᵐ[S.dVg.restrict S.Ω] T (φ i) - T (φ j) :=
      hTL2_sub (φ i) (φ j) (hφ_l2 i) (hφ_l2 j)
    have hsm_diff : φ i - φ j ∈ SmoothDomQ S p q := smoothDomQ_sub (hφ_sm i) (hφ_sm j)
    have hTdiff_domQ : T (φ i - φ j) ∈ C83.W9.DomQ S p q :=
      smoothDomQ_subset_domQ hp hqn
        (locFormTanBessel_mem_smoothDomQ S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm
          hsm_diff)
    rw [← Q1Diag_congr_ae hq1 hae hTdiff_domQ]
    calc S.Q1Diag (T (φ i - φ j))
        ≤ CQ1 * (S.Q1Diag (φ i - φ j) + gradL2NormSq S (φ i - φ j)) :=
          hTQ1_bd (φ i - φ j) hsm_diff
      _ ≤ CQ1 * (2 * (E i + E j)) := mul_le_mul_of_nonneg_left (hφ_diff_bd i j) hCQ1_nn
      _ = (2 * CQ1) * (E i + E j) := by ring
  have hTG_diff : ∀ i j, gradL2NormSq S (T (φ i) - T (φ j)) ≤ (2 * CG) * (E i + E j) := by
    intro i j
    have hae : T (φ i - φ j) =ᵐ[S.dVg.restrict S.Ω] T (φ i) - T (φ j) :=
      hTL2_sub (φ i) (φ j) (hφ_l2 i) (hφ_l2 j)
    have hsm_diff : φ i - φ j ∈ SmoothDomQ S p q := smoothDomQ_sub (hφ_sm i) (hφ_sm j)
    have hTdiff_sm : T (φ i - φ j) ∈ SmoothDomQ S p q :=
      locFormTanBessel_mem_smoothDomQ S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm hsm_diff
    have hTdiff_grad : ∀ k : Fin (2 * n), ∃ g, IsWeakCoordDeriv S k (T (φ i - φ j)) g := fun k =>
      ⟨_, isWeakCoordDeriv_of_smoothOnClosureW9 S k hTdiff_sm.1⟩
    rw [← gradL2NormSq_congr_ae hae hTdiff_grad]
    calc gradL2NormSq S (T (φ i - φ j))
        ≤ CG * (gradL2NormSq S (φ i - φ j) + S.l2NormSq (φ i - φ j)) :=
          hTG_bd (φ i - φ j) hsm_diff
      _ ≤ CG * (S.Q1Diag (φ i - φ j) + gradL2NormSq S (φ i - φ j)) :=
          mul_le_mul_of_nonneg_left
            (by linarith [l2NormSq_le_Q1Diag S (φ i - φ j)]) hCG_nn
      _ ≤ CG * (2 * (E i + E j)) := mul_le_mul_of_nonneg_left (hφ_diff_bd i j) hCG_nn
      _ = (2 * CG) * (E i + E j) := by ring
  -- 1. Weak dbar of T u via completeness of L2G
  obtain ⟨g_db, hg_db_l2, hg_db_norm, hg_db_sq⟩ := exists_l2Limit_of_cauchy_bound S
    (fun j => S.weakDbar (T (φ j)))
    (fun j => (memL2Form_weakDbar_of_domQ (hTφ_domQ j)).2.1)
    E hφ_lim (2 * CQ1) (by linarith) fun i j => by
      rw [← l2NormSq_congr_ae (weakDbar_sub_ae (hTφ_domQ i).1 (hTφ_domQ j).1)]
      calc S.l2NormSq (S.weakDbar (T (φ i) - T (φ j)))
          ≤ S.Q1Diag (T (φ i) - T (φ j)) := by
            unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
            linarith [S.l2NormSq_nonneg (S.dbarStar (T (φ i) - T (φ j))),
              S.l2NormSq_nonneg (T (φ i) - T (φ j))]
        _ ≤ (2 * CQ1) * (E i + E j) := hTQ1_diff i j
  have hTu_isDbar : C83.W9.IsWeakDbar S (T u) g_db :=
    isWeakDbar_tendsto (fun j => S.weakDbar_spec (hTφ_domQ j).1)
      hTu_l2 hg_db_l2 hTφ_l2norm_lim hg_db_norm
  have hTu_domDbar : T u ∈ C83.W9.DomDbar S p q := ⟨g_db, hTu_isDbar⟩
  -- 2. Weak dbar* of T u via completeness of L2G
  obtain ⟨w_ds, hw_ds_l2, hw_ds_norm, hw_ds_sq⟩ := exists_l2Limit_of_cauchy_bound S
    (fun j => S.dbarStar (T (φ j)))
    (fun j => (memL2Form_weakDbar_of_domQ (hTφ_domQ j)).2.2)
    E hφ_lim (2 * CQ1) (by linarith) fun i j => by
      rw [← l2NormSq_congr_ae (dbarStar_sub_ae hq1 (hTφ_domQ i).2 (hTφ_domQ j).2)]
      calc S.l2NormSq (S.dbarStar (T (φ i) - T (φ j)))
          ≤ S.Q1Diag (T (φ i) - T (φ j)) := by
            unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
            linarith [S.l2NormSq_nonneg (S.weakDbar (T (φ i) - T (φ j))),
              S.l2NormSq_nonneg (T (φ i) - T (φ j))]
        _ ≤ (2 * CQ1) * (E i + E j) := hTQ1_diff i j
  have hTu_isDbarStar : C83.W9.IsDbarStar S (T u) w_ds :=
    isDbarStar_tendsto hq1 hqn (fun j => S.dbarStar_spec (hTφ_domQ j).2)
      hTu_l2 hw_ds_l2 hTφ_l2norm_lim hw_ds_norm
  have hTu_domDbarStar : T u ∈ C83.W9.DomDbarStar S p q := ⟨w_ds, hTu_isDbarStar⟩
  have hTu_domQ : T u ∈ C83.W9.DomQ S p q := ⟨hTu_domDbar, hTu_domDbarStar⟩
  -- 3. Weak coordinate derivatives ∂_{x_k} (T u) via completeness of L2G
  have hTu_grad_full : ∀ k : Fin (2 * n),
      ∃ g : PQForm n p q, IsWeakCoordDeriv S k (T u) g ∧
        Filter.Tendsto (fun j => S.l2NormSq (partialDirWeak S (T (φ j)) k - g))
          Filter.atTop (𝓝 0) := by
    intro k
    obtain ⟨g_k, hg_k_l2, hg_k_norm, hg_k_sq⟩ := exists_l2Limit_of_cauchy_bound S
      (fun j => partialDirWeak S (T (φ j)) k)
      (fun j => partialDirWeak_memL2 S (T (φ j)) k)
      E hφ_lim (2 * CG) (by linarith) fun i j => by
        rw [← l2NormSq_congr_ae (partialDirWeak_sub_ae k (hTφ_grad i k) (hTφ_grad j k))]
        calc S.l2NormSq (partialDirWeak S (T (φ i) - T (φ j)) k)
            ≤ gradL2NormSq S (T (φ i) - T (φ j)) :=
              Finset.single_le_sum (f := fun l => S.l2NormSq (partialDirWeak S (T (φ i) - T (φ j)) l))
                (fun l _ => S.l2NormSq_nonneg _) (Finset.mem_univ k)
          _ ≤ (2 * CG) * (E i + E j) := hTG_diff i j
    exact ⟨g_k, isWeakCoordDeriv_tendsto k (fun j => hasWeakCoordDeriv_exists k (hTφ_grad j k))
      hTu_l2 hg_k_l2 hTφ_l2norm_lim hg_k_norm, hg_k_sq⟩
  have hTu_grad : ∀ k : Fin (2 * n), ∃ g : PQForm n p q, IsWeakCoordDeriv S k (T u) g :=
    fun k => let ⟨g, hg, _⟩ := hTu_grad_full k; ⟨g, hg⟩
  -- 4. Assemble InSmoothH1Closure with approximant sequence j ↦ T (φ j)
  refine ⟨hTu_domQ, hTu_grad, fun j => T (φ j), hTφ_sm, ?_⟩
  have hlim_db : Filter.Tendsto (fun j => S.l2NormSq (S.weakDbar (T (φ j) - T u)))
      Filter.atTop (𝓝 0) := by
    refine hg_db_sq.congr fun j => ?_
    have hae : S.weakDbar (T (φ j) - T u) =ᵐ[S.dVg.restrict S.Ω]
        S.weakDbar (T (φ j)) - g_db :=
      (weakDbar_sub_ae (hTφ_domQ j).1 hTu_domDbar).trans
        (Filter.EventuallyEq.rfl.sub (weakDbar_eq_ae_of_isWeakDbar hTu_isDbar))
    exact (l2NormSq_congr_ae hae).symm
  have hlim_ds : Filter.Tendsto (fun j => S.l2NormSq (S.dbarStar (T (φ j) - T u)))
      Filter.atTop (𝓝 0) := by
    refine hw_ds_sq.congr fun j => ?_
    have hae : S.dbarStar (T (φ j) - T u) =ᵐ[S.dVg.restrict S.Ω]
        S.dbarStar (T (φ j)) - w_ds :=
      (dbarStar_sub_ae hq1 (hTφ_domQ j).2 hTu_domDbarStar).trans
        (Filter.EventuallyEq.rfl.sub (dbarStar_eq_ae_of_isDbarStar hTu_isDbarStar))
    exact (l2NormSq_congr_ae hae).symm
  have hlim_q1 : Filter.Tendsto (fun j => S.Q1Diag (T (φ j) - T u)) Filter.atTop (𝓝 0) := by
    have h := (hlim_db.add hlim_ds).add hTφ_l2sq_lim
    simpa only [add_zero, C83.W9.Setting.Q1Diag, C83.W9.Setting.QDiag] using h
  have hlim_grad : Filter.Tendsto (fun j => gradL2NormSq S (T (φ j) - T u)) Filter.atTop (𝓝 0) := by
    have hsum : Filter.Tendsto
        (fun j => ∑ k : Fin (2 * n), S.l2NormSq (partialDirWeak S (T (φ j) - T u) k))
        Filter.atTop (𝓝 (∑ _k : Fin (2 * n), (0 : ℝ))) := by
      refine tendsto_finsetSum Finset.univ fun k _ => ?_
      obtain ⟨g_k, hg_k, hg_k_sq⟩ := hTu_grad_full k
      refine hg_k_sq.congr fun j => ?_
      have hae : partialDirWeak S (T (φ j) - T u) k =ᵐ[S.dVg.restrict S.Ω]
          partialDirWeak S (T (φ j)) k - g_k :=
        (partialDirWeak_sub_ae k (hTφ_grad j k) (hTu_grad k)).trans
          (Filter.EventuallyEq.rfl.sub (partialDirWeak_eq_ae_of_isWeakCoordDeriv k hg_k))
      exact (l2NormSq_congr_ae hae).symm
    simpa [gradL2NormSq] using hsum
  simpa only [add_zero] using hlim_q1.add hlim_grad

end Catlin.Standard.FourierSobolev.KN.RegularizeElliptic
