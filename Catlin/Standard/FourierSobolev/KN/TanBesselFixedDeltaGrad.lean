import Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaH1
import Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaL2
import Catlin.Standard.FourierSobolev.KN.RegEll.Comm.Base

/-!
# Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaGrad

Fixed-`δ` gradient and adjoint `Q₁`/gradient bounds for the localized tangential Bessel operator
`T = TangentialBesselOp.locFormTanBessel S sys r δ m χ` and its metric adjoint
`T* = CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ` (`lib-p10-kn-tanBesselFixedDeltaGrad`).

Public results (all at fixed `δ > 0`, `r + 2 ≤ 2 m`, for `ψ ∈ SmoothDomQ S p q`):
1. `locFormTanBessel_grad_bound`: `gradL2NormSq S (T ψ) ≤ C * (gradL2NormSq S ψ + S.l2NormSq ψ)`.
2. `tanBesselMetricAdjoint_mem_smoothDomQ`: `T* ψ ∈ SmoothDomQ S p q` (K1a').
3. `tanBesselMetricAdjoint_q1_bound`: `S.Q1Diag (T* ψ) ≤ C * (S.Q1Diag ψ + gradL2NormSq S ψ)` (F2*).
4. `tanBesselMetricAdjoint_grad_bound`:
   `gradL2NormSq S (T* ψ) ≤ C * (gradL2NormSq S ψ + S.l2NormSq ψ)`.
5. `tanBessel_fixedDelta_h1_grad_package`: conjunction of (1)–(4).

The proofs factor `T* u = κ_div • T (κ_mul • u)` with smooth compactly supported multipliers
`κ_mul, κ_div` supported in `U`, and combine the chart `H¹` energy machinery of
`TanBesselFixedDeltaH1` and `CommutatorQ1` (via `open private`) with a reverse chart-`H¹` to
`gradL2NormSq` bound.
-/

set_option autoImplicit false

open Catlin MeasureTheory
open scoped ContDiff ENNReal Topology ComplexConjugate InnerProductSpace

namespace Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaGrad

open Catlin.Standard.FourierSobolev.KN.RegularizeElliptic
open Catlin.Standard.FourierSobolev.KN.CommutatorQ1
open Catlin.Standard.FourierSobolev.KN.TanBesselFixedDelta

open private T_tan normSqH normSqH_nonneg q1_tildeCoeff_compact_schwartz_lift
  q1_T_tan_ccInf_schwartz_lift contDiff_cutoff_chart contDiff_cutoff_chart_mul
  contDiff_tildeKappa_cutoff_helpers ofCoeff_smul_at ofCoeff_eq_of_eq_at
  ofCoeff_pqForm_eq_zero_at formFiber_ext_coeff q1_tanBessel_for_W_forms
  q1_tanBessel_chart_coeffs_match q1_tanBessel_Q1_Φ_eq evalFirstOrderOp
  evalFirstOrderOp_contDiff_hasCompactSupport isAddHaar_chartSpace
  measurePreserving_cnToChartCLE continuousOn_kappa measurableSet_halfSpaceOpen
  normSqH_add_le normSqH_bdd_mul_le normSqH_congr_halfSpace q1Diag_eq_q1_re_of_domQ
  lintegral_normSq_lt_top_of_memLp
  from Catlin.Standard.FourierSobolev.KN.CommutatorQ1

open private chartH1Energy chartH1Energy_nonneg chartH1Energy_lift_le chartH1Energy_T_tan_le
  normSqH_evalFirstOrderOp_le re_integral_mul_conj_weight_le memLp_halfSpace_of_contDiff
  contDiff_partialChart hasCompactSupport_partialChart partialChart_congr_halfSpace
  exists_norm_bound_nonneg l2NormSq_real_smul_le' memL2Form_real_smul'
  classicalDir_eq_fderiv
  from Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaH1

section Conjugation

/-- Pointwise conjugation identity: `T* u = κ_div • T (κ_mul • u)` for all `u`, where `κ_mul` and
`κ_div` are smooth compactly supported real functions supported in `U`. -/
private lemma exists_tanBesselMetricAdjoint_eq_conj {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r δ : ℝ) (m : ℕ) :
    ∃ κ_mul κ_div : Cn n → ℝ,
      ContDiff ℝ ∞ κ_mul ∧ HasCompactSupport κ_mul ∧ tsupport κ_mul ⊆ U ∧
      ContDiff ℝ ∞ κ_div ∧ HasCompactSupport κ_div ∧ tsupport κ_div ⊆ U ∧
      ∀ u : PQForm n p q,
        CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ u =
          fun z => (κ_div z : ℂ) • TangentialBesselOp.locFormTanBessel S sys r δ m χ
            (fun w => (κ_mul w : ℂ) • u w) z := by
  classical
  let _ := hχ_cd
  obtain ⟨ψ, hψ_cd, hψ_cs, hψ_sub, _, Vψ, _, hVψ_sub, hψ_eq1⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff hχ_cs.isCompact hU hχ_sub
  let κ_mul : Cn n → ℝ := fun z => if z ∈ sys.Uc then ψ z * sys.tildeKappa (sys.Ψ z) else 0
  let κ_div : Cn n → ℝ := fun z => if z ∈ sys.Uc then ψ z / sys.tildeKappa (sys.Ψ z) else 0
  obtain ⟨hκm_cd, hκm_cs, hκm_sub, hκd_cd, hκd_cs, hκd_sub⟩ :=
    contDiff_tildeKappa_cutoff_helpers sys hU_sub hψ_cd hψ_cs hψ_sub
  have hψχ : ∀ z, ψ z * χ z = χ z := fun z => by
    by_cases hz : z ∈ tsupport χ
    · rw [hψ_eq1 z (hVψ_sub hz), one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  refine ⟨κ_mul, κ_div, hκm_cd, hκm_cs, hκm_sub, hκd_cd, hκd_cs, hκd_sub, fun u => ?_⟩
  let u' : PQForm n p q := fun z => (κ_mul z : ℂ) • u z
  let φ : PQForm n p q := TangentialBesselOp.locFormTanBessel S sys r δ m χ u'
  have hv_eq : (fun z => (χ z : ℂ) • u' z) =
      fun z => if z ∈ sys.Uc then ((sys.tildeKappa (sys.Ψ z) * χ z : ℝ) : ℂ) • u z else 0 := by
    funext z
    by_cases hz : z ∈ sys.Uc
    · simp only [u', κ_mul, hz, ↓reduceIte, smul_smul]
      congr 1
      norm_cast
      rw [← mul_assoc, mul_comm (χ z) (ψ z), hψχ z, mul_comm]
    · have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport fun hmem => hz (hU_sub (hχ_sub hmem))
      simp [hz, hχ0]
  funext z
  change CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ u z = (κ_div z : ℂ) • φ z
  by_cases hz : z ∈ sys.Uc
  · have hT_z : CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ u z =
        sys.ofCoeff (PQForm.ofCoeff fun I J w =>
          if w ∈ sys.Uc then
            (χ w / sys.tildeKappa (sys.Ψ w) : ℂ) *
              TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys (fun w' =>
                if w' ∈ sys.Uc then ((sys.tildeKappa (sys.Ψ w') * χ w' : ℝ) : ℂ) • u w' else 0)
                I J) (sys.Ψ w)
          else 0) z := rfl
    have hφ_z : φ z =
        sys.ofCoeff (PQForm.ofCoeff fun I J w =>
          if w ∈ sys.Uc then
            (χ w : ℂ) *
              TangentialBesselOp.tanBesselL2 r δ m
                (C83.W9.tildeCoeff sys (fun w' => (χ w' : ℂ) • u' w') I J) (sys.Ψ w)
          else 0) z := rfl
    rw [hT_z, hφ_z, ofCoeff_smul_at sys]
    refine ofCoeff_eq_of_eq_at sys (formFiber_ext_coeff fun I J => ?_)
    rw [FormFiber.coeff_smul]
    change (PQForm.ofCoeff _).coeff I J z = (κ_div z : ℂ) * (PQForm.ofCoeff _).coeff I J z
    rw [PQForm.coeff_ofCoeff, PQForm.coeff_ofCoeff]
    simp only [hz, ↓reduceIte, hv_eq, ← mul_assoc]
    congr 1
    dsimp [κ_div]
    simp only [hz, ↓reduceIte]
    norm_cast
    rw [div_mul_eq_mul_div, hψχ z]
  · have hκ0 : κ_div z = 0 := by simp [κ_div, hz]
    rw [hκ0, Complex.ofReal_zero, zero_smul]
    have hT_z : CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ u z =
        sys.ofCoeff (PQForm.ofCoeff fun I J w =>
          if w ∈ sys.Uc then
            (χ w / sys.tildeKappa (sys.Ψ w) : ℂ) *
              TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys (fun w' =>
                if w' ∈ sys.Uc then ((sys.tildeKappa (sys.Ψ w') * χ w' : ℝ) : ℂ) • u w' else 0)
                I J) (sys.Ψ w)
          else 0) z := rfl
    rw [hT_z]
    refine ofCoeff_pqForm_eq_zero_at sys _ fun I J => ?_
    simp [hz]

/-- (K1a') Smooth level of (K1'): the metric adjoint `T* = tanBesselMetricAdjoint S sys r δ m χ`
maps `SmoothDomQ S p q` into itself at fixed `δ > 0`. -/
theorem tanBesselMetricAdjoint_mem_smoothDomQ {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {u : PQForm n p q} (hu : u ∈ SmoothDomQ S p q) :
    CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ u ∈ SmoothDomQ S p q := by
  obtain ⟨κ_mul, κ_div, hκm_cd, -, -, hκd_cd, -, -, hadj_eq⟩ :=
    exists_tanBesselMetricAdjoint_eq_conj (p := p) (q := q) S sys hU hU_sub hχ_cd hχ_cs hχ_sub r δ m
  rw [hadj_eq u]
  exact smoothDomQ_smul_real hκd_cd
    (locFormTanBessel_mem_smoothDomQ S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm
      (smoothDomQ_smul_real hκm_cd hu))

end Conjugation

section RealMultiplierGrad

/-- Multiplication by a smooth compactly supported real function is bounded on `H¹` for forms
smooth on `closure Ω`. -/
private lemma gradL2NormSq_real_smul_le {n p q : ℕ} (S : C83.W9.Setting n)
    {f : Cn n → ℝ} (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : PQForm n p q, C83.W9.SmoothOnClosureW9 S.Ω v →
      gradL2NormSq S (fun z => (f z : ℂ) • v z) ≤ C * (gradL2NormSq S v + S.l2NormSq v) := by
  classical
  obtain ⟨Bf_raw, hBf_raw⟩ := hf_cs.exists_bound_of_continuous hf_cd.continuous
  let Bf : ℝ := max Bf_raw 0
  have hBf0 : 0 ≤ Bf := le_max_right _ _
  have hBf : ∀ z, |f z| ≤ Bf := fun z => by
    have h := hBf_raw z
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  let df : Fin (2 * n) → Cn n → ℝ := fun k z => fderiv ℝ f z (coordVec n k)
  have hdf_cd : ∀ k, ContDiff ℝ ∞ (df k) := fun k =>
    (hf_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hdf_cs : ∀ k, HasCompactSupport (df k) := fun k => by
    refine HasCompactSupport.of_support_subset_isCompact hf_cs.isCompact fun w hw => ?_
    by_contra hnot
    have hev0 : f =ᶠ[𝓝 w] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(tsupport f)ᶜ, (isClosed_tsupport f).isOpen_compl.mem_nhds hnot,
          fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
    exact hw (by simp [df, hev0.fderiv_eq])
  choose Bdf_raw hBdf_raw using fun k => (hdf_cs k).exists_bound_of_continuous (hdf_cd k).continuous
  let Bdf : ℝ := ∑ k : Fin (2 * n), max (Bdf_raw k) 0
  have hBdf0 : 0 ≤ Bdf := Finset.sum_nonneg fun k _ => le_max_right _ _
  have hBdf : ∀ k z, |df k z| ≤ Bdf := fun k z => by
    have h := hBdf_raw k z
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_left _ _).trans
      (Finset.single_le_sum (f := fun k => max (Bdf_raw k) 0)
        (fun _ _ => le_max_right _ _) (Finset.mem_univ k)))
  let C : ℝ := 2 * Bf ^ 2 + (2 * n : ℝ) * (2 * Bdf ^ 2)
  refine ⟨C, by positivity, fun v hv => ?_⟩
  have hv_l2 : C83.W9.MemL2Form S v :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuousOn_closure
      hv.continuousOn
  have hk : ∀ k : Fin (2 * n),
      S.l2NormSq (partialDirWeak S (fun z => (f z : ℂ) • v z) k) ≤
        2 * Bf ^ 2 * S.l2NormSq (partialDirWeak S v k) + 2 * Bdf ^ 2 * S.l2NormSq v := by
    intro k
    have hwk_v := isWeakCoordDeriv_of_smoothOnClosureW9 S k hv
    have hwk_fv := isWeakCoordDeriv_cutoff_real S k hwk_v hf_cd
    have hdfc_eq : ∀ z, fderiv ℝ (fun w => (f w : ℂ)) z (coordVec n k) = (df k z : ℂ) := by
      intro z
      have hfd := Complex.ofRealCLM.hasFDerivAt.comp z (hf_cd.differentiable (by simp) z).hasFDerivAt
      change fderiv ℝ (Complex.ofRealCLM ∘ f) z (coordVec n k) = _
      rw [hfd.fderiv]
      rfl
    have hae : partialDirWeak S (fun z => (f z : ℂ) • v z) k =ᵐ[S.dVg.restrict S.Ω]
        (fun z => (f z : ℂ) • classicalDir S k v z) + (fun z => (df k z : ℂ) • v z) := by
      filter_upwards [partialDirWeak_eq_ae_of_isWeakCoordDeriv k hwk_fv] with z hz
      rw [hz, Pi.add_apply, hdfc_eq z]
    rw [l2NormSq_congr_ae hae]
    have hdk_l2 : C83.W9.MemL2Form S (classicalDir S k v) := hwk_v.2.1
    have hm1 := memL2Form_real_smul' hf_cd.continuous hBf hdk_l2
    have hm2 := memL2Form_real_smul' (hdf_cd k).continuous (hBdf k) hv_l2
    have hadd := l2NormSq_add_le hm1 hm2
    have h1 := l2NormSq_real_smul_le' hf_cd.continuous hBf hdk_l2
    have h2 := l2NormSq_real_smul_le' (hdf_cd k).continuous (hBdf k) hv_l2
    have hcl_eq : S.l2NormSq (classicalDir S k v) = S.l2NormSq (partialDirWeak S v k) :=
      l2NormSq_congr_ae (partialDirWeak_eq_ae_classicalDir k hv).symm
    rw [hcl_eq] at h1
    nlinarith
  have hsum : gradL2NormSq S (fun z => (f z : ℂ) • v z) ≤
      2 * Bf ^ 2 * gradL2NormSq S v + (2 * n : ℝ) * (2 * Bdf ^ 2) * S.l2NormSq v := by
    unfold gradL2NormSq
    calc ∑ k : Fin (2 * n), S.l2NormSq (partialDirWeak S (fun z => (f z : ℂ) • v z) k)
        ≤ ∑ k : Fin (2 * n), (2 * Bf ^ 2 * S.l2NormSq (partialDirWeak S v k) +
            2 * Bdf ^ 2 * S.l2NormSq v) := Finset.sum_le_sum fun k _ => hk k
      _ = 2 * Bf ^ 2 * (∑ k : Fin (2 * n), S.l2NormSq (partialDirWeak S v k)) +
            (2 * n : ℝ) * (2 * Bdf ^ 2) * S.l2NormSq v := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hgr0 := gradL2NormSq_nonneg S v
  have hl20 := S.l2NormSq_nonneg v
  have h1 : 0 ≤ (2 * n : ℝ) * (2 * Bdf ^ 2) * gradL2NormSq S v := by positivity
  have h2 : 0 ≤ 2 * Bf ^ 2 * S.l2NormSq v := by positivity
  dsimp only [C]
  linarith

end RealMultiplierGrad

section GradBound

private lemma opNorm_le_sum_chartBasisVec {n : ℕ} (hn : 1 ≤ n)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : C87.ChartSpace n →L[ℝ] F) :
    ‖L‖ ≤ ∑ μ : Fin (2 * n), ‖L (C87.chartBasisVec n μ)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have hdecomp : v = ∑ μ : Fin (2 * n), C87.chartCoordCLM n μ v • C87.chartBasisVec n μ := by
    apply Prod.ext
    · ext i
      change v.1 i = (∑ μ : Fin (2 * n), C87.chartCoordCLM n μ v • C87.chartBasisVec n μ).1 i
      rw [Prod.fst_sum]
      rw [show (∑ μ : Fin (2 * n), (C87.chartCoordCLM n μ v • C87.chartBasisVec n μ).1) i =
          ∑ μ : Fin (2 * n), (C87.chartCoordCLM n μ v • C87.chartBasisVec n μ).1 i from
        map_sum (EuclideanSpace.proj i : C87.TangentialSpace (2 * n - 1) →L[ℝ] ℝ) _ _]
      have hfst : ∀ μ : Fin (2 * n),
          (C87.chartCoordCLM n μ v • C87.chartBasisVec n μ).1 i =
            if h : μ.val < 2 * n - 1 then
              v.1 ⟨μ.val, h⟩ * (EuclideanSpace.single ⟨μ.val, h⟩ (1 : ℝ)) i
            else 0 := fun μ => by
        unfold C87.chartCoordCLM C87.chartBasisVec
        split_ifs with h
        · simp [PiLp.smul_apply]
        · simp
      simp_rw [hfst]
      let μ₀ : Fin (2 * n) := ⟨i.val, by omega⟩
      rw [Finset.sum_eq_single μ₀]
      · have hlt : μ₀.val < 2 * n - 1 := i.isLt
        simp only [hlt, ↓reduceDIte, μ₀]
        have hi : (⟨i.val, i.isLt⟩ : Fin (2 * n - 1)) = i := rfl
        simp [hi]
      · intro μ _ hne
        split_ifs with h
        · have hne' : (⟨μ.val, h⟩ : Fin (2 * n - 1)) ≠ i := fun heq =>
            hne (Fin.ext (by simpa [μ₀] using congrArg Fin.val heq))
          simp [hne'.symm]
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ μ₀) hnot
    · rw [Prod.snd_sum]
      have hsnd : ∀ μ : Fin (2 * n),
          (C87.chartCoordCLM n μ v • C87.chartBasisVec n μ).2 =
            if μ.val < 2 * n - 1 then 0 else v.2 := fun μ => by
        unfold C87.chartCoordCLM C87.chartBasisVec
        split_ifs with h
        · simp
        · simp
      simp_rw [hsnd]
      let μ₁ : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
      rw [Finset.sum_eq_single μ₁]
      · simp [μ₁]
      · intro μ _ hne
        have hlt : μ.val < 2 * n - 1 := by
          have := μ.isLt
          have hne_val : μ.val ≠ 2 * n - 1 := fun heq => hne (Fin.ext heq)
          omega
        simp [hlt]
      · intro hnot; exact absurd (Finset.mem_univ μ₁) hnot
  have hcoord : ∀ μ : Fin (2 * n), |C87.chartCoordCLM n μ v| ≤ ‖v‖ := fun μ => by
    unfold C87.chartCoordCLM
    split_ifs with h
    · change |v.1 ⟨μ.val, h⟩| ≤ ‖v‖
      calc |v.1 ⟨μ.val, h⟩| = ‖v.1 ⟨μ.val, h⟩‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖v.1‖ := PiLp.norm_apply_le v.1 _
        _ ≤ ‖v‖ := le_max_left _ _
    · change |v.2| ≤ ‖v‖
      calc |v.2| = ‖v.2‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖v‖ := le_max_right _ _
  calc ‖L v‖ = ‖∑ μ : Fin (2 * n), C87.chartCoordCLM n μ v • L (C87.chartBasisVec n μ)‖ := by
        conv_lhs => rw [hdecomp]
        simp [map_sum, map_smul]
    _ ≤ ∑ μ : Fin (2 * n), ‖C87.chartCoordCLM n μ v • L (C87.chartBasisVec n μ)‖ := norm_sum_le _ _
    _ = ∑ μ : Fin (2 * n), |C87.chartCoordCLM n μ v| * ‖L (C87.chartBasisVec n μ)‖ := by
        simp [norm_smul]
    _ ≤ ∑ μ : Fin (2 * n), ‖v‖ * ‖L (C87.chartBasisVec n μ)‖ :=
        Finset.sum_le_sum fun μ _ => mul_le_mul_of_nonneg_right (hcoord μ) (norm_nonneg _)
    _ = (∑ μ : Fin (2 * n), ‖L (C87.chartBasisVec n μ)‖) * ‖v‖ := by
        rw [← Finset.mul_sum]; ring

private lemma contDiffOn_ofFrameCoeff_single {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (b : FormIdx n p q) :
    ContDiffOn ℝ ∞
      (fun w => C87.ofFrameCoeff (fun a => sys.L a w) (EuclideanSpace.single b (1 : ℂ)))
      sys.Uc := by
  let A : Cn n → Matrix (Fin n) (Fin n) ℂ := fun z =>
    C83.W9.coframeMatrix (fun a => sys.coframe a z)
  let g : PQForm n p q := fun z =>
    C87.exteriorMap (A z) ((A z).map conj) (EuclideanSpace.single b (1 : ℂ))
  have hg_eq : Set.EqOn
      (fun w => C87.ofFrameCoeff (fun a => sys.L a w) (EuclideanSpace.single b (1 : ℂ)))
      g sys.Uc := by
    intro z hz
    dsimp only [C87.ofFrameCoeff, g]
    have hfm : C87.frameMatrix (fun a => sys.L a z) = (A z)⁻¹ :=
      C83.W9.frameMatrix_dualFrameAt (fun a => sys.coframe a z)
    have hinv : (C87.frameMatrix (fun a => sys.L a z))⁻¹ = A z := by
      rw [hfm, Matrix.nonsing_inv_nonsing_inv _
        (sys.orthonormal_coframe z hz).det_coframeMatrix_ne_zero.isUnit]
    rw [hinv]
  refine (?_ : ContDiffOn ℝ ∞ g sys.Uc).congr hg_eq
  rw [show ContDiffOn ℝ ∞ g sys.Uc ↔
      ∀ IJ : FormIdx n p q, ContDiffOn ℝ ∞ (PQForm.coeff g IJ.1 IJ.2) sys.Uc from
    contDiffOn_piLp (𝕜 := ℝ) 2]
  rintro ⟨I, J⟩
  have hA : ∀ (r c : Fin n), ContDiffOn ℝ ∞ (fun z => A z r c) sys.Uc := fun r c =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp (sys.smooth_coframe r) c
  have hdet1 : ∀ I' : MultiIdx n p,
      ContDiffOn ℝ ∞ (fun z => ((A z).submatrix I'.toTuple I.toTuple).det) sys.Uc := by
    intro I'
    have heq : (fun z => ((A z).submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin p, A z (I'.toTuple (σ r)) (I.toTuple r) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun r _ => hA _ _)
  have hdet2 : ∀ J' : MultiIdx n q,
      ContDiffOn ℝ ∞ (fun z => (((A z).map conj).submatrix J'.toTuple J.toTuple).det) sys.Uc := by
    intro J'
    have heq : (fun z => (((A z).map conj).submatrix J'.toTuple J.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin q, conj (A z (J'.toTuple (σ r)) (J.toTuple r)) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun r _ => Complex.conjCLE.contDiff.comp_contDiffOn (hA _ _))
  have hc : PQForm.coeff g I J =
      fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        FormFiber.coeff (EuclideanSpace.single b (1 : ℂ) : FormFiber n p q) I' J' *
          ((A z).submatrix I'.toTuple I.toTuple).det *
          (((A z).map conj).submatrix J'.toTuple J.toTuple).det := rfl
  rw [hc]
  exact ContDiffOn.sum fun I' _ => ContDiffOn.sum fun J' _ =>
    (contDiffOn_const.mul (hdet1 I')).mul (hdet2 J')

private lemma ofFrameCoeff_sum {n p q : ℕ} {ι : Type*} (L : Fin n → Cn n) (s : Finset ι)
    (f : ι → FormFiber n p q) :
    C87.ofFrameCoeff L (∑ i ∈ s, f i) = ∑ i ∈ s, C87.ofFrameCoeff L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Standard.Algebra.exteriorMap_zero _ _
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact Standard.Algebra.exteriorMap_add _ _ _ _

/-- Pointwise derivative bound on `Ω ∩ K`: if `Φ` is smooth on `Ω̄` and its chart coefficients
agree on `H_-` with `H`, then `|∂_k Φ(z)|_g² ≤ A ∑_b (∑_μ |∂_μ H_b(Ψ z)|² + |H_b(Ψ z)|²)`. -/
private lemma classicalDir_fiberNormSq_le_of_eq_tildeCoeff {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {K : Set (Cn n)} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ sys.Uc) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ Φ : PQForm n p q, C83.W9.SmoothOnClosureW9 S.Ω Φ →
      ∀ H : FormIdx n p q → C87.ChartSpace n → ℂ,
        (∀ b, ContDiff ℝ ∞ (H b) ∧ HasCompactSupport (H b)) →
        (∀ b (y : C87.ChartSpace n), y.2 < 0 → H b y = C83.W9.tildeCoeff sys Φ b.1 b.2 y) →
        ∀ (k : Fin (2 * n)), ∀ z ∈ S.Ω ∩ K,
          S.fiberNormSq z (classicalDir S k Φ z) ≤
            A * ∑ b : FormIdx n p q,
              ((∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖ ^ 2) +
                ‖H b (sys.Ψ z)‖ ^ 2) := by
  classical
  let e : FormIdx n p q → PQForm n p q := fun b w =>
    C87.ofFrameCoeff (fun a => sys.L a w) (EuclideanSpace.single b (1 : ℂ))
  have he_cd : ∀ b, ContDiffOn ℝ ∞ (e b) sys.Uc := fun b =>
    contDiffOn_ofFrameCoeff_single sys b
  have hDe_cont : ∀ b, ContinuousOn (fun z => fderiv ℝ (e b) z) sys.Uc := fun b =>
    (he_cd b).continuousOn_fderiv_of_isOpen sys.isOpen_Uc (by simp)
  obtain ⟨Be_raw, hBe_raw⟩ := hK_comp.exists_bound_of_continuousOn
    (f := fun z => ∑ b, ‖e b z‖)
    (continuousOn_finsetSum _ fun b _ => ((he_cd b).continuousOn.mono hK_sub).norm)
  obtain ⟨BDe_raw, hBDe_raw⟩ := hK_comp.exists_bound_of_continuousOn
    (f := fun z => ∑ b, ‖fderiv ℝ (e b) z‖)
    (continuousOn_finsetSum _ fun b _ => ((hDe_cont b).mono hK_sub).norm)
  obtain ⟨BΨ_raw, hBΨ_raw⟩ := hK_comp.exists_bound_of_continuousOn
    ((sys.smooth_Ψ.continuousOn_fderiv_of_isOpen sys.isOpen_Uc (by simp)).mono hK_sub)
  let Be : ℝ := max Be_raw 0
  let BDe : ℝ := max BDe_raw 0
  let BΨ : ℝ := max BΨ_raw 0
  have hBe0 : 0 ≤ Be := le_max_right _ _
  have hBDe0 : 0 ≤ BDe := le_max_right _ _
  have hBΨ0 : 0 ≤ BΨ := le_max_right _ _
  have hBe : ∀ b, ∀ z ∈ K, ‖e b z‖ ≤ Be := fun b z hz =>
    (Finset.single_le_sum (f := fun b => ‖e b z‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
      ((Real.le_norm_self _).trans ((hBe_raw z hz).trans (le_max_left _ _)))
  have hBDe : ∀ b, ∀ z ∈ K, ‖fderiv ℝ (e b) z‖ ≤ BDe := fun b z hz =>
    (Finset.single_le_sum (f := fun b => ‖fderiv ℝ (e b) z‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ b)).trans
      ((Real.le_norm_self _).trans ((hBDe_raw z hz).trans (le_max_left _ _)))
  have hBΨ : ∀ z ∈ K, ‖fderiv ℝ sys.Ψ z‖ ≤ BΨ := fun z hz =>
    (hBΨ_raw z hz).trans (le_max_left _ _)
  let Bcoord : ℝ := ∑ k : Fin (2 * n), ‖coordVec n k‖
  have hBcoord0 : 0 ≤ Bcoord := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hBcoord : ∀ k, ‖coordVec n k‖ ≤ Bcoord := fun k =>
    Finset.single_le_sum (f := fun k => ‖coordVec n k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  obtain ⟨c₁, c₂, hc₁_pos, hc₁₂, hc_bdd⟩ := W9KohnNirenberg.fiberNormSq_bounds_closure S p q
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁_pos hc₁₂
  let M : ℝ := max (BDe * Bcoord) (BΨ * Bcoord * Be)
  have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  let Nidx : ℝ := Fintype.card (FormIdx n p q)
  have hNidx0 : 0 ≤ Nidx := Nat.cast_nonneg _
  let A : ℝ := c₂ * (M ^ 2 * Nidx * (2 * (2 * n + 1 : ℝ)))
  refine ⟨A, by positivity, fun Φ hΦ H hH hH_eq k z ⟨hzΩ, hzK⟩ => ?_⟩
  have hzUc : z ∈ sys.Uc := hK_sub hzK
  have hΦ_cd : ContDiffOn ℝ ∞ Φ S.Ω := by
    rw [contDiffOn_infty]; intro m; simpa using (hΦ m).1
  have hΦ_diff : DifferentiableAt ℝ Φ z :=
    (hΦ_cd.differentiableOn (by simp)).differentiableAt (S.isOpen_Ω.mem_nhds hzΩ)
  have hev : Φ =ᶠ[𝓝 z] fun w => ∑ b : FormIdx n p q, H b (sys.Ψ w) • e b w := by
    have hopen : IsOpen (S.Ω ∩ sys.Uc) := S.isOpen_Ω.inter sys.isOpen_Uc
    filter_upwards [hopen.mem_nhds ⟨hzΩ, hzUc⟩] with w ⟨hwΩ, hwUc⟩
    have hwy : (sys.Ψ w).2 < 0 := by
      rw [sys.last_eq_r w hwUc, ← S.isDefining_r.mem_iff w (sys.Uc_sub_Vr hwUc)]
      exact hwΩ
    have hdet := (sys.orthonormal_L hwUc).det_frameMatrix_ne_zero
    let c : FormFiber n p q := C87.frameCoeff (fun a => sys.L a w) (Φ w)
    have hc_eq : ∀ b : FormIdx n p q, H b (sys.Ψ w) = c b := fun b => by
      rw [hH_eq b (sys.Ψ w) hwy]
      have hw_img : sys.Ψ w ∈ sys.Ψ '' sys.Uc := ⟨w, hwUc, rfl⟩
      dsimp only [C83.W9.tildeCoeff]
      simp only [hw_img, hwy.le, and_self, ↓reduceIte, sys.left_inv w hwUc]
      rfl
    have hdec : c = ∑ b : FormIdx n p q, c b • EuclideanSpace.single b (1 : ℂ) := by
      ext b'; simp [Pi.single_apply]
    calc Φ w = C87.ofFrameCoeff (fun a => sys.L a w) c :=
          (C87.ofFrameCoeff_frameCoeff hdet (Φ w)).symm
      _ = C87.ofFrameCoeff (fun a => sys.L a w)
            (∑ b : FormIdx n p q, c b • EuclideanSpace.single b (1 : ℂ)) := by rw [← hdec]
      _ = ∑ b : FormIdx n p q, C87.ofFrameCoeff (fun a => sys.L a w)
            (c b • EuclideanSpace.single b (1 : ℂ)) := ofFrameCoeff_sum _ _ _
      _ = ∑ b : FormIdx n p q, H b (sys.Ψ w) • e b w := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hc_eq b]
          exact Standard.Algebra.exteriorMap_smul _ _ (c b) _
  have hΨ_fd : HasFDerivAt sys.Ψ (fderiv ℝ sys.Ψ z) z :=
    ((sys.smooth_Ψ.differentiableOn (by simp)).differentiableAt
      (sys.isOpen_Uc.mem_nhds hzUc)).hasFDerivAt
  let D : Cn n →L[ℝ] FormFiber n p q :=
    ∑ b : FormIdx n p q,
      (H b (sys.Ψ z) • fderiv ℝ (e b) z +
        ((fderiv ℝ (H b) (sys.Ψ z)).comp (fderiv ℝ sys.Ψ z)).smulRight (e b z))
  have hsum_fd : HasFDerivAt (fun w => ∑ b : FormIdx n p q, H b (sys.Ψ w) • e b w) D z := by
    refine HasFDerivAt.fun_sum fun b _ => ?_
    have hHb_fd : HasFDerivAt (H b) (fderiv ℝ (H b) (sys.Ψ z)) (sys.Ψ z) :=
      ((hH b).1.differentiable (by simp) (sys.Ψ z)).hasFDerivAt
    have hcomp := hHb_fd.comp z hΨ_fd
    have heb_fd : HasFDerivAt (e b) (fderiv ℝ (e b) z) z :=
      (((he_cd b).differentiableOn (by simp)).differentiableAt
        (sys.isOpen_Uc.mem_nhds hzUc)).hasFDerivAt
    exact hcomp.smul heb_fd
  have hcl_eq : classicalDir S k Φ z = D (coordVec n k) := by
    rw [classicalDir_eq_fderiv S k hzΩ hΦ_diff, hev.fderiv_eq, hsum_fd.fderiv]
  have hterm : ∀ b : FormIdx n p q,
      ‖(H b (sys.Ψ z) • fderiv ℝ (e b) z +
          ((fderiv ℝ (H b) (sys.Ψ z)).comp (fderiv ℝ sys.Ψ z)).smulRight (e b z))
        (coordVec n k)‖ ≤
      M * (‖H b (sys.Ψ z)‖ + ∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖) := by
    intro b
    rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖H b (sys.Ψ z) • fderiv ℝ (e b) z (coordVec n k)‖ ≤
        M * ‖H b (sys.Ψ z)‖ := by
      rw [norm_smul]
      calc ‖H b (sys.Ψ z)‖ * ‖fderiv ℝ (e b) z (coordVec n k)‖
          ≤ ‖H b (sys.Ψ z)‖ * (‖fderiv ℝ (e b) z‖ * ‖coordVec n k‖) :=
            mul_le_mul_of_nonneg_left ((fderiv ℝ (e b) z).le_opNorm _) (norm_nonneg _)
        _ ≤ ‖H b (sys.Ψ z)‖ * (BDe * Bcoord) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hBDe b z hzK) (hBcoord k) (norm_nonneg _) hBDe0) (norm_nonneg _)
        _ ≤ ‖H b (sys.Ψ z)‖ * M := mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)
        _ = M * ‖H b (sys.Ψ z)‖ := mul_comm _ _
    have h2 : ‖fderiv ℝ (H b) (sys.Ψ z) (fderiv ℝ sys.Ψ z (coordVec n k)) • e b z‖ ≤
        M * ∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖ := by
      rw [norm_smul]
      have hop : ‖fderiv ℝ (H b) (sys.Ψ z)‖ ≤
          ∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖ :=
        opNorm_le_sum_chartBasisVec S.hn (fderiv ℝ (H b) (sys.Ψ z))
      have harg : ‖fderiv ℝ sys.Ψ z (coordVec n k)‖ ≤ BΨ * Bcoord :=
        ((fderiv ℝ sys.Ψ z).le_opNorm _).trans
          (mul_le_mul (hBΨ z hzK) (hBcoord k) (norm_nonneg _) hBΨ0)
      have hfv : ‖fderiv ℝ (H b) (sys.Ψ z) (fderiv ℝ sys.Ψ z (coordVec n k))‖ ≤
          (∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖) * (BΨ * Bcoord) :=
        ((fderiv ℝ (H b) (sys.Ψ z)).le_opNorm _).trans
          (mul_le_mul hop harg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
      calc ‖fderiv ℝ (H b) (sys.Ψ z) (fderiv ℝ sys.Ψ z (coordVec n k))‖ * ‖e b z‖
          ≤ ((∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖) * (BΨ * Bcoord)) * Be :=
            mul_le_mul hfv (hBe b z hzK) (norm_nonneg _)
              (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
        _ = (BΨ * Bcoord * Be) * ∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖ := by ring
        _ ≤ M * ∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have := add_le_add h1 h2
    linarith
  have hnorm : ‖classicalDir S k Φ z‖ ≤
      M * ∑ b : FormIdx n p q,
        (‖H b (sys.Ψ z)‖ + ∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖) := by
    rw [hcl_eq]
    dsimp only [D]
    rw [sum_apply, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hterm b)
  have hsq_b : ∀ b : FormIdx n p q,
      (‖H b (sys.Ψ z)‖ + ∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖) ^ 2 ≤
      2 * (2 * n + 1 : ℝ) *
        ((∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖ ^ 2) + ‖H b (sys.Ψ z)‖ ^ 2) := by
    intro b
    set X : ℝ := ‖H b (sys.Ψ z)‖
    set Y : ℝ := ∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖
    set S2 : ℝ := ∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖ ^ 2
    have hY2 : Y ^ 2 ≤ (2 * n : ℝ) * S2 := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun μ : Fin (2 * n) => ‖C87.partialChart μ (H b) (sys.Ψ z)‖)
      simpa [Finset.card_univ, Fintype.card_fin, Y, S2] using h1
    have hS20 : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hX20 : 0 ≤ X ^ 2 := sq_nonneg _
    have hn0 : (0 : ℝ) ≤ 2 * n := by positivity
    clear_value X Y S2
    nlinarith [sq_nonneg (X - Y)]
  have hsq_norm : ‖classicalDir S k Φ z‖ ^ 2 ≤
      M ^ 2 * Nidx * (2 * (2 * n + 1 : ℝ)) *
        ∑ b : FormIdx n p q,
          ((∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖ ^ 2) + ‖H b (sys.Ψ z)‖ ^ 2) := by
    have h1 : ‖classicalDir S k Φ z‖ ^ 2 ≤
        (M * ∑ b : FormIdx n p q,
          (‖H b (sys.Ψ z)‖ + ∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun b : FormIdx n p q =>
        ‖H b (sys.Ψ z)‖ + ∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖)
    simp only [Finset.card_univ] at h2
    have h3 : (∑ b : FormIdx n p q,
          (‖H b (sys.Ψ z)‖ + ∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖) ^ 2) ≤
        2 * (2 * n + 1 : ℝ) * ∑ b : FormIdx n p q,
          ((∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖ ^ 2) + ‖H b (sys.Ψ z)‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ => hsq_b b
    calc ‖classicalDir S k Φ z‖ ^ 2
        ≤ M ^ 2 * (∑ b : FormIdx n p q,
            (‖H b (sys.Ψ z)‖ + ∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖)) ^ 2 := by
          rw [mul_pow] at h1; exact h1
      _ ≤ M ^ 2 * (Nidx * ∑ b : FormIdx n p q,
            (‖H b (sys.Ψ z)‖ + ∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ ≤ M ^ 2 * (Nidx * (2 * (2 * n + 1 : ℝ) * ∑ b : FormIdx n p q,
            ((∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖ ^ 2) + ‖H b (sys.Ψ z)‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hNidx0) (sq_nonneg _)
      _ = _ := by ring
  exact (hc_bdd z (subset_closure hzΩ) (classicalDir S k Φ z)).2.trans
    (by
      dsimp only [A]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsq_norm hc₂_pos.le)

/-- Reverse chart-`H¹` bound: for a smooth form `Φ` vanishing off a compact `K ⊆ sys.Uc` whose
chart coefficients agree on `H_-` with a smooth compactly supported `H`,
`gradL2NormSq S Φ ≤ C * chartH1Energy H` with `C` depending only on `S, sys, K`. -/
private lemma gradL2NormSq_le_chartH1Energy {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {K : Set (Cn n)} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ sys.Uc) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Φ : PQForm n p q, C83.W9.SmoothOnClosureW9 S.Ω Φ →
      (∀ z ∈ S.Ω, z ∉ K → Φ z = 0) →
      ∀ H : FormIdx n p q → C87.ChartSpace n → ℂ,
        (∀ b, ContDiff ℝ ∞ (H b) ∧ HasCompactSupport (H b)) →
        (∀ b (y : C87.ChartSpace n), y.2 < 0 → H b y = C83.W9.tildeCoeff sys Φ b.1 b.2 y) →
        gradL2NormSq S Φ ≤ C * chartH1Energy H := by
  classical
  obtain ⟨A, hA0, hpt_all⟩ :=
    classicalDir_fiberNormSq_le_of_eq_tildeCoeff (p := p) (q := q) S sys hK_comp hK_sub
  have hKcl_comp : IsCompact (closure S.Ω ∩ K) := hK_comp.inter_left isClosed_closure
  have hKcl_sub : closure S.Ω ∩ K ⊆ sys.Uc := Set.inter_subset_right.trans hK_sub
  have hImg_comp : IsCompact (sys.Ψ '' (closure S.Ω ∩ K)) :=
    hKcl_comp.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono hKcl_sub)
  obtain ⟨κmax_raw, hκmax_raw⟩ := hImg_comp.exists_bound_of_continuousOn
    (sys.contDiffOn_tildeKappa.continuousOn.mono (Set.image_mono hKcl_sub))
  let κmax : ℝ := max κmax_raw 0
  have hκmax0 : 0 ≤ κmax := le_max_right _ _
  have hκmax : ∀ y ∈ sys.Ψ '' (closure S.Ω ∩ K), sys.tildeKappa y ≤ κmax := fun y hy =>
    (Real.le_norm_self _).trans ((hκmax_raw y hy).trans (le_max_left _ _))
  refine ⟨(2 * n : ℝ) * (κmax * A), by positivity, fun Φ hΦ hΦ_van H hH hH_eq => ?_⟩
  have hpt := hpt_all Φ hΦ H hH hH_eq
  have hvan_cl : ∀ k : Fin (2 * n), ∀ z ∈ S.Ω, z ∉ K → classicalDir S k Φ z = 0 := by
    intro k z hzΩ hzK
    have hΦ_cd : ContDiffOn ℝ ∞ Φ S.Ω := by
      rw [contDiffOn_infty]; intro m; simpa using (hΦ m).1
    have hΦ_diff : DifferentiableAt ℝ Φ z :=
      (hΦ_cd.differentiableOn (by simp)).differentiableAt (S.isOpen_Ω.mem_nhds hzΩ)
    have hev : Φ =ᶠ[𝓝 z] (0 : PQForm n p q) := by
      have hopen : IsOpen (S.Ω ∩ Kᶜ) := S.isOpen_Ω.inter hK_comp.isClosed.isOpen_compl
      filter_upwards [hopen.mem_nhds ⟨hzΩ, hzK⟩] with w hw
      exact hΦ_van w hw.1 hw.2
    rw [classicalDir_eq_fderiv S k hzΩ hΦ_diff, hev.fderiv_eq]
    simp
  let S₀ : Set (Cn n) := S.Ω ∩ K
  have hS₀_meas : MeasurableSet S₀ := S.isOpen_Ω.measurableSet.inter hK_comp.measurableSet
  have hS₀_sub : S₀ ⊆ sys.Uc := Set.inter_subset_right.trans hK_sub
  have hLeft : ∀ z ∈ sys.Uc, sys.Ψinv (sys.Ψ z) = z := sys.left_inv
  have hRight : ∀ y ∈ sys.Ψ '' sys.Uc, sys.Ψ (sys.Ψinv y) = y := by
    rintro y ⟨z, hz, rfl⟩; rw [sys.left_inv z hz]
  have hMapsΨ : Set.MapsTo sys.Ψinv (sys.Ψ '' sys.Uc) sys.Uc := by
    rintro y ⟨z, hz, rfl⟩; rwa [sys.left_inv z hz]
  have hκ_meas : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z)) (volume.restrict S₀) :=
    (((continuousOn_kappa S).mono (Set.inter_subset_left.trans subset_closure)).aemeasurable
      hS₀_meas).ennreal_ofReal
  have hΨ_img_meas : MeasurableSet (sys.Ψ '' S₀) :=
    Catlin.Standard.Calculus.ChangeOfVariables.measurableSet_image_of_diffeo
      sys.isOpen_image sys.smooth_Ψinv.continuousOn (Set.mapsTo_image sys.Ψ sys.Uc)
      hLeft hRight hS₀_meas hS₀_sub
  have hΨ_img_sub : sys.Ψ '' S₀ ⊆ C83.W9.HalfSpaceOpen n := by
    rintro y ⟨z, ⟨hzΩ, hzK⟩, rfl⟩
    change (sys.Ψ z).2 < 0
    rw [sys.last_eq_r z (hK_sub hzK), ← S.isDefining_r.mem_iff z (sys.Uc_sub_Vr (hK_sub hzK))]
    exact hzΩ
  have hH_mem : ∀ b, MemLp (H b) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun b =>
    memLp_halfSpace_of_contDiff (hH b).1 (hH b).2
  have hdH_mem : ∀ b μ, MemLp (C87.partialChart μ (H b)) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    fun b μ => memLp_halfSpace_of_contDiff (contDiff_partialChart μ (hH b).1)
      (hasCompactSupport_partialChart μ (hH b).2)
  let eChart : C87.ChartSpace n → ℝ≥0∞ := fun y =>
    ∑ b : FormIdx n p q,
      ((∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) y‖ₑ ^ 2) + ‖H b y‖ₑ ^ 2)
  have heChart_eq : (∫⁻ y in C83.W9.HalfSpaceOpen n, eChart y ∂volume) =
      ∑ b : FormIdx n p q,
        ((∑ μ : Fin (2 * n), ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖C87.partialChart μ (H b) y‖ₑ ^ 2 ∂volume) +
          ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖H b y‖ₑ ^ 2 ∂volume) := by
    have hμ_am : ∀ b, AEMeasurable
        (fun y => ∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) y‖ₑ ^ 2)
        (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun b =>
      Finset.aemeasurable_fun_sum Finset.univ fun μ _ =>
        (hdH_mem b μ).aestronglyMeasurable.enorm.pow_const 2
    have hb_am : ∀ b, AEMeasurable
        (fun y => (∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) y‖ₑ ^ 2) + ‖H b y‖ₑ ^ 2)
        (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun b =>
      (hμ_am b).add ((hH_mem b).aestronglyMeasurable.enorm.pow_const 2)
    dsimp only [eChart]
    rw [lintegral_finsetSum' Finset.univ fun b _ => hb_am b]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [lintegral_add_left' (hμ_am b)]
    congr 1
    exact lintegral_finsetSum' Finset.univ fun μ _ =>
      (hdH_mem b μ).aestronglyMeasurable.enorm.pow_const 2
  have heChart_lt : (∫⁻ y in C83.W9.HalfSpaceOpen n, eChart y ∂volume) < ⊤ := by
    rw [heChart_eq]
    refine ENNReal.sum_lt_top.mpr fun b _ =>
      ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun μ _ =>
        lintegral_normSq_lt_top_of_memLp (hdH_mem b μ),
        lintegral_normSq_lt_top_of_memLp (hH_mem b)⟩
  have heChart_toReal : (∫⁻ y in C83.W9.HalfSpaceOpen n, eChart y ∂volume).toReal = chartH1Energy H := by
    rw [heChart_eq, ENNReal.toReal_sum fun b _ =>
      (ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun μ _ =>
        lintegral_normSq_lt_top_of_memLp (hdH_mem b μ),
        lintegral_normSq_lt_top_of_memLp (hH_mem b)⟩).ne]
    unfold chartH1Energy
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ENNReal.toReal_add
      (ENNReal.sum_lt_top.mpr fun μ _ => lintegral_normSq_lt_top_of_memLp (hdH_mem b μ)).ne
      (lintegral_normSq_lt_top_of_memLp (hH_mem b)).ne,
      ENNReal.toReal_sum fun μ _ => (lintegral_normSq_lt_top_of_memLp (hdH_mem b μ)).ne]
    rfl
  have hk : ∀ k : Fin (2 * n), S.l2NormSq (partialDirWeak S Φ k) ≤ κmax * A * chartH1Energy H := by
    intro k
    rw [l2NormSq_congr_ae (partialDirWeak_eq_ae_classicalDir k hΦ)]
    have hdk_l2 : C83.W9.MemL2Form S (classicalDir S k Φ) :=
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuousOn_closure
        (by simpa using (smoothOnClosureW9_classicalDir S k hΦ).continuousOn)
    have hnn_ae : 0 ≤ᵐ[S.dVg.restrict S.Ω] fun z => S.fiberNormSq z (classicalDir S k Φ z) := by
      filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
      exact C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) _
    have hlint_eq : ENNReal.ofReal (S.l2NormSq (classicalDir S k Φ)) =
        ∫⁻ z in S.Ω, ENNReal.ofReal (S.fiberNormSq z (classicalDir S k Φ z)) ∂S.dVg :=
      ofReal_integral_eq_lintegral_ofReal hdk_l2.2 hnn_ae
    have hlint_S₀ : (∫⁻ z in S.Ω, ENNReal.ofReal (S.fiberNormSq z (classicalDir S k Φ z)) ∂S.dVg) =
        ∫⁻ z in S₀, ENNReal.ofReal (S.fiberNormSq z (classicalDir S k Φ z)) ∂S.dVg := by
      rw [← lintegral_indicator S.isOpen_Ω.measurableSet, ← lintegral_indicator hS₀_meas]
      refine lintegral_congr fun z => ?_
      by_cases hzΩ : z ∈ S.Ω
      · by_cases hzK : z ∈ K
        · have hzS₀ : z ∈ S₀ := ⟨hzΩ, hzK⟩
          simp [hzΩ, hzS₀]
        · have hzS₀ : z ∉ S₀ := fun h => hzK h.2
          simp [hzΩ, hzS₀, hvan_cl k z hzΩ hzK, C83.W9.Setting.fiberNormSq, C87.fiberMetricNormSq,
            C87.fiberMetricInner]
      · have hzS₀ : z ∉ S₀ := fun h => hzΩ h.1
        simp [hzΩ, hzS₀]
    have hch : (∫⁻ z in S₀, ENNReal.ofReal (S.fiberNormSq z (classicalDir S k Φ z)) ∂S.dVg) =
        ∫⁻ y in sys.Ψ '' S₀,
          ENNReal.ofReal (sys.tildeKappa y) *
            ENNReal.ofReal (S.fiberNormSq (sys.Ψinv y) (classicalDir S k Φ (sys.Ψinv y))) ∂volume := by
      have := isAddHaar_chartSpace n
      exact Catlin.Standard.Calculus.ChangeOfVariables.lintegral_withDensity_equiv_eq_lintegral_inv
        (C87.cnToChartCLE S.hn) (measurePreserving_cnToChartCLE S.hn)
        sys.isOpen_image (sys.smooth_Ψinv.differentiableOn (by simp))
        (Set.mapsTo_image sys.Ψ sys.Uc) hMapsΨ hLeft hRight hS₀_meas hS₀_sub hκ_meas
        (fun z => ENNReal.ofReal (S.fiberNormSq z (classicalDir S k Φ z)))
    have hlint_le : ENNReal.ofReal (S.l2NormSq (classicalDir S k Φ)) ≤
        ENNReal.ofReal (κmax * A) * ∫⁻ y in C83.W9.HalfSpaceOpen n, eChart y ∂volume := by
      rw [hlint_eq, hlint_S₀, hch]
      calc (∫⁻ y in sys.Ψ '' S₀,
              ENNReal.ofReal (sys.tildeKappa y) *
                ENNReal.ofReal (S.fiberNormSq (sys.Ψinv y) (classicalDir S k Φ (sys.Ψinv y))) ∂volume)
          ≤ ∫⁻ y in sys.Ψ '' S₀, ENNReal.ofReal (κmax * A) * eChart y ∂volume := by
            refine setLIntegral_mono' hΨ_img_meas fun y hy => ?_
            obtain ⟨z, ⟨hzΩ, hzK⟩, rfl⟩ := hy
            rw [sys.left_inv z (hK_sub hzK)]
            have hκ_le := hκmax (sys.Ψ z) ⟨z, ⟨subset_closure hzΩ, hzK⟩, rfl⟩
            have hκ_nn : 0 ≤ sys.tildeKappa (sys.Ψ z) :=
              (sys.tildeKappa_pos ⟨z, hK_sub hzK, rfl⟩).le
            have hfib_nn : 0 ≤ S.fiberNormSq z (classicalDir S k Φ z) :=
              C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hzΩ)) _
            have hptz := hpt k z ⟨hzΩ, hzK⟩
            have hreal : sys.tildeKappa (sys.Ψ z) * S.fiberNormSq z (classicalDir S k Φ z) ≤
                (κmax * A) * ∑ b : FormIdx n p q,
                  ((∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖ ^ 2) +
                    ‖H b (sys.Ψ z)‖ ^ 2) := by
              calc sys.tildeKappa (sys.Ψ z) * S.fiberNormSq z (classicalDir S k Φ z)
                  ≤ κmax * (A * ∑ b : FormIdx n p q,
                      ((∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖ ^ 2) +
                        ‖H b (sys.Ψ z)‖ ^ 2)) :=
                    mul_le_mul hκ_le hptz hfib_nn hκmax0
                _ = _ := by ring
            have he_ofReal : ENNReal.ofReal (∑ b : FormIdx n p q,
                  ((∑ μ : Fin (2 * n), ‖C87.partialChart μ (H b) (sys.Ψ z)‖ ^ 2) +
                    ‖H b (sys.Ψ z)‖ ^ 2)) = eChart (sys.Ψ z) := by
              rw [ENNReal.ofReal_sum_of_nonneg fun _ _ =>
                add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _),
                ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
                ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
              congr 1
              refine Finset.sum_congr rfl fun μ _ => ?_
              rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
            rw [← ENNReal.ofReal_mul hκ_nn, ← he_ofReal, ← ENNReal.ofReal_mul (mul_nonneg hκmax0 hA0)]
            exact ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (κmax * A) * ∫⁻ y in sys.Ψ '' S₀, eChart y ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (κmax * A) * ∫⁻ y in C83.W9.HalfSpaceOpen n, eChart y ∂volume :=
            mul_le_mul' le_rfl (lintegral_mono_set hΨ_img_sub)
    calc S.l2NormSq (classicalDir S k Φ)
        = (ENNReal.ofReal (S.l2NormSq (classicalDir S k Φ))).toReal :=
          (ENNReal.toReal_ofReal (S.l2NormSq_nonneg _)).symm
      _ ≤ (ENNReal.ofReal (κmax * A) * ∫⁻ y in C83.W9.HalfSpaceOpen n, eChart y ∂volume).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top heChart_lt.ne) hlint_le
      _ = κmax * A * chartH1Energy H := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hκmax0 hA0), heChart_toReal]
  unfold gradL2NormSq
  calc ∑ k : Fin (2 * n), S.l2NormSq (partialDirWeak S Φ k)
      ≤ ∑ _k : Fin (2 * n), κmax * A * chartH1Energy H := Finset.sum_le_sum fun k _ => hk k
    _ = (2 * n : ℝ) * (κmax * A) * chartH1Energy H := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- Fixed-`δ` gradient bound for `T = locFormTanBessel S sys r δ m χ` on `SmoothDomQ`:
`‖∇(T ψ)‖² ≤ C (‖∇ψ‖² + ‖ψ‖²)`. -/
theorem locFormTanBessel_grad_bound {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ ∈ SmoothDomQ S p q,
      gradL2NormSq S (TangentialBesselOp.locFormTanBessel S sys r δ m χ ψ) ≤
        C * (gradL2NormSq S ψ + S.l2NormSq ψ) := by
  classical
  have hm0 : r ≤ (2 * m : ℝ) := by linarith
  obtain ⟨χ₁, hχ₁_cd, hχ₁_cs, hχ₁_sub, _, V, _, hχV, hχ₁_eq1⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff hχ_cs.isCompact hU hχ_sub
  have hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1 := fun z hz => hχ₁_eq1 z (hχV hz)
  let χtd : C87.ChartSpace n → ℝ := fun y => if y ∈ sys.Ψ '' sys.Uc then χ (sys.Ψinv y) else 0
  obtain ⟨hχtd_cd, hχtd_cs, _⟩ := contDiff_cutoff_chart sys hU_sub hχ_cd hχ_cs hχ_sub
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  let Ky : Set (C87.ChartSpace n) := sys.Ψ '' tsupport χ
  have hKy_comp : IsCompact Ky :=
    hχ_cs.isCompact.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono (hχ_sub.trans hU_sub))
  have hKy_sub_img : Ky ⊆ sys.Ψ '' sys.Uc := Set.image_mono (hχ_sub.trans hU_sub)
  have hχtd_ts_Ky : tsupport χtd ⊆ Ky := closure_minimal (fun y hy => by
    by_contra hnot; apply hy
    dsimp only [χtd]; split_ifs with hyUc
    · exact image_eq_zero_of_notMem_tsupport fun hm => hnot ⟨sys.Ψinv y, hm, sys.right_inv hyUc⟩
    · rfl) hKy_comp.isClosed
  have hχtd_ts_img : tsupport χtd ⊆ sys.Ψ '' sys.Uc := hχtd_ts_Ky.trans hKy_sub_img
  obtain ⟨η₁, hη₁_cd, hη₁_cs, hη₁_sub, _, hη₁_one⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact hKy_comp sys.isOpen_image
      hKy_sub_img
  have hη₁_ts : ∀ y ∈ tsupport χtd, η₁ y = 1 := fun y hy => hη₁_one y (hχtd_ts_Ky hy)
  let κtd_fn : C87.ChartSpace n → ℝ := fun y =>
    if y ∈ sys.Ψ '' sys.Uc then η₁ y * sys.tildeKappa y else 0
  let κtd_inv : C87.ChartSpace n → ℝ := fun y =>
    if y ∈ sys.Ψ '' sys.Uc then η₁ y * (sys.tildeKappa y)⁻¹ else 0
  have hκ_c_lift := contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs
    hη₁_sub (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa)
  have hκ_fn_eq : κtd_fn = fun y => (if y ∈ sys.Ψ '' sys.Uc then
      (η₁ y : ℂ) * (sys.tildeKappa y : ℂ) else 0).re := by
    funext y; dsimp only [κtd_fn]; split_ifs
    · rw [← Complex.ofReal_mul, Complex.ofReal_re]
    · exact Complex.zero_re.symm
  have hκ_cd : ContDiff ℝ ∞ κtd_fn := hκ_fn_eq ▸ Complex.reCLM.contDiff.comp hκ_c_lift.1
  have hκ_cs : HasCompactSupport κtd_fn := hκ_fn_eq ▸ hκ_c_lift.2.1.comp_left Complex.zero_re
  have hκC_cd : ContDiff ℝ ∞ (fun z => (κtd_fn z : ℂ)) := Complex.ofRealCLM.contDiff.comp hκ_cd
  have hκC_cs : HasCompactSupport (fun z => (κtd_fn z : ℂ)) :=
    hκ_cs.comp_left Complex.ofReal_zero
  have hχtd_in : ∀ y ∈ sys.Ψ '' sys.Uc, χtd y = χ (sys.Ψinv y) := fun y hyUc => by
    dsimp only [χtd]; simp only [hyUc, ↓reduceIte]
  have hχtd_out : ∀ y, y ∉ sys.Ψ '' sys.Uc → χtd y = 0 := fun y hyUc => by
    dsimp only [χtd]; simp only [hyUc, ↓reduceIte]
  have hκ_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → κtd_fn y = η₁ y * sys.tildeKappa y := fun y hyUc => by
    dsimp only [κtd_fn]; simp only [hyUc, ↓reduceIte]
  have hκi_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → κtd_inv y = η₁ y * (sys.tildeKappa y)⁻¹ :=
    fun y hyUc => by dsimp only [κtd_inv]; simp only [hyUc, ↓reduceIte]
  obtain ⟨C1, hC1, h1⟩ := chartH1Energy_lift_le (p := p) (q := q) S sys hχ₁_cd hχ₁_cs
    (hχ₁_sub.trans hU_sub)
  obtain ⟨CT, hCT, hTb⟩ := chartH1Energy_T_tan_le (ι := FormIdx n p q) r m hm0 hδ hχtd_cd hχtd_cs
  obtain ⟨C3, hC3, h3⟩ := gradL2NormSq_le_chartH1Energy (p := p) (q := q) S sys hχ_cs.isCompact
    (hχ_sub.trans hU_sub)
  refine ⟨C3 * CT * C1, by positivity, fun ψ hψ => ?_⟩
  have hTψ_dom : TangentialBesselOp.locFormTanBessel S sys r δ m χ ψ ∈ SmoothDomQ S p q :=
    locFormTanBessel_mem_smoothDomQ S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm hψ
  have hTψ_van : ∀ z ∈ S.Ω, z ∉ tsupport χ →
      TangentialBesselOp.locFormTanBessel S sys r δ m χ ψ z = 0 := by
    intro z _ hzK
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hzK
    dsimp only [TangentialBesselOp.locFormTanBessel]
    refine ofCoeff_pqForm_eq_zero_at sys _ fun I J => ?_
    simp [hχ0]
  have hψ₁_sm : C83.W9.SmoothOnClosureW9 S.Ω (fun z => (χ₁ z : ℂ) • ψ z) :=
    smoothOnClosureW9_smul_real S hχ₁_cd hψ.1
  have hψ₁_van : ∀ z : Cn n, z ∉ tsupport χ₁ → (fun z => (χ₁ z : ℂ) • ψ z) z = 0 := fun z hz => by
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hG_ex := fun b : FormIdx n p q => q1_tildeCoeff_compact_schwartz_lift sys hU_sub
    hχ₁_cs.isCompact hχ₁_sub hψ₁_sm hψ₁_van b.1 b.2
  choose G hG_cd hG_cs hG_eq using hG_ex
  have hG : ∀ b, ContDiff ℝ ∞ (G b) ∧ HasCompactSupport (G b) := fun b => ⟨hG_cd b, hG_cs b⟩
  have hGΦ_ex := fun b : FormIdx n p q =>
    q1_T_tan_ccInf_schwartz_lift r δ m hδ hm0 hχtd_cd hχtd_cs (hG b).1 (hG b).2
  choose G_Φ hGΦ_cd hGΦ_cs hGΦ_eq_T hGΦ_out using hGΦ_ex
  have hGΦ : ∀ b, ContDiff ℝ ∞ (G_Φ b) ∧ HasCompactSupport (G_Φ b) :=
    fun b => ⟨hGΦ_cd b, hGΦ_cs b⟩
  let G_tot : FormIdx n p q → C87.ChartSpace n → ℂ := fun b y => (κtd_fn y : ℂ) * G_Φ b y
  have hGt_cd : ∀ b, ContDiff ℝ ∞ (G_tot b) := fun b => hκC_cd.mul (hGΦ_cd b)
  have hT_ex := fun b : FormIdx n p q =>
    q1_T_tan_ccInf_schwartz_lift r δ m hδ hm0 hχtd_cd hχtd_cs (hGt_cd b) hκC_cs.mul_right
  choose T_Gtot _ _ hTG_eq hTG_out using hT_ex
  obtain ⟨hΦ_tc_eq, _⟩ := q1_tanBessel_chart_coeffs_match sys r δ m hδ hm0 χ χ₁ hχ_eq χtd η₁
    κtd_fn κtd_inv hχtd_in hχtd_out hχC_cd hχC_cs hχtd_ts_img hη₁_ts hκ_def hκi_def ψ G G_Φ
    G_tot T_Gtot (fun b => (hG b).1) hG_eq hGΦ_eq_T hGt_cd (fun _ _ _ => rfl) hTG_eq hTG_out
  have hgr := h3 _ hTψ_dom.1 hTψ_van G_Φ hGΦ hΦ_tc_eq
  have hEΦ := hTb G G_Φ hG hGΦ_eq_T
  have hEG := h1 ψ hψ.1 G hG hG_eq
  calc gradL2NormSq S (TangentialBesselOp.locFormTanBessel S sys r δ m χ ψ)
      ≤ C3 * chartH1Energy G_Φ := hgr
    _ ≤ C3 * (CT * chartH1Energy G) := mul_le_mul_of_nonneg_left hEΦ hC3
    _ ≤ C3 * (CT * (C1 * (gradL2NormSq S ψ + S.l2NormSq ψ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEG hCT) hC3
    _ = C3 * CT * C1 * (gradL2NormSq S ψ + S.l2NormSq ψ) := by ring

/-- Fixed-`δ` gradient bound for `T* = tanBesselMetricAdjoint S sys r δ m χ` on `SmoothDomQ`:
`‖∇(T* ψ)‖² ≤ C (‖∇ψ‖² + ‖ψ‖²)`. -/
theorem tanBesselMetricAdjoint_grad_bound {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ ∈ SmoothDomQ S p q,
      gradL2NormSq S (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ ψ) ≤
        C * (gradL2NormSq S ψ + S.l2NormSq ψ) := by
  obtain ⟨κ_mul, κ_div, hκm_cd, hκm_cs, -, hκd_cd, hκd_cs, -, hadj_eq⟩ :=
    exists_tanBesselMetricAdjoint_eq_conj (p := p) (q := q) S sys hU hU_sub hχ_cd hχ_cs hχ_sub r δ m
  obtain ⟨Cdiv, hCdiv, hdiv⟩ := gradL2NormSq_real_smul_le (p := p) (q := q) S hκd_cd hκd_cs
  obtain ⟨Cmul, hCmul, hmul⟩ := gradL2NormSq_real_smul_le (p := p) (q := q) S hκm_cd hκm_cs
  obtain ⟨CTg, hCTg, hTg⟩ :=
    locFormTanBessel_grad_bound (p := p) (q := q) S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ
  obtain ⟨CTL, hCTL, hTL, -⟩ :=
    locFormTanBessel_l2_package (p := p) (q := q) S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ
  obtain ⟨Bm_raw, hBm_raw⟩ := hκm_cs.exists_bound_of_continuous hκm_cd.continuous
  let Bm : ℝ := max Bm_raw 0
  have hBm : ∀ z, |κ_mul z| ≤ Bm := fun z => by
    have h := hBm_raw z; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  let K : ℝ := Cdiv * ((CTg + CTL) * (Cmul + Bm ^ 2))
  refine ⟨K, by positivity, fun ψ hψ => ?_⟩
  set ψ' : PQForm n p q := fun w => (κ_mul w : ℂ) • ψ w with hψ'_def
  set φ : PQForm n p q := TangentialBesselOp.locFormTanBessel S sys r δ m χ ψ' with hφ_def
  have hψ'_dom : ψ' ∈ SmoothDomQ S p q := smoothDomQ_smul_real hκm_cd hψ
  have hTψ'_dom : φ ∈ SmoothDomQ S p q :=
    locFormTanBessel_mem_smoothDomQ S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm hψ'_dom
  have hψ_l2 : C83.W9.MemL2Form S ψ :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuousOn_closure hψ.1.continuousOn
  have hψ'_l2 : C83.W9.MemL2Form S ψ' :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuousOn_closure hψ'_dom.1.continuousOn
  rw [hadj_eq ψ]
  change gradL2NormSq S (fun z => (κ_div z : ℂ) • φ z) ≤ K * (gradL2NormSq S ψ + S.l2NormSq ψ)
  have h1 : gradL2NormSq S (fun z => (κ_div z : ℂ) • φ z) ≤
      Cdiv * (gradL2NormSq S φ + S.l2NormSq φ) := hdiv φ hTψ'_dom.1
  have h2 : gradL2NormSq S φ ≤ CTg * (gradL2NormSq S ψ' + S.l2NormSq ψ') := hTg ψ' hψ'_dom
  have h3 : S.l2NormSq φ ≤ CTL * S.l2NormSq ψ' := (hTL ψ' hψ'_l2).2
  have h4 : gradL2NormSq S ψ' ≤ Cmul * (gradL2NormSq S ψ + S.l2NormSq ψ) := hmul ψ hψ.1
  have h5 : S.l2NormSq ψ' ≤ Bm ^ 2 * S.l2NormSq ψ := l2NormSq_real_smul_le' hκm_cd.continuous hBm hψ_l2
  have hgr_ψ' := gradL2NormSq_nonneg S ψ'
  have hgr_ψ := gradL2NormSq_nonneg S ψ
  have hstep1 : gradL2NormSq S φ + S.l2NormSq φ ≤
      (CTg + CTL) * (gradL2NormSq S ψ' + S.l2NormSq ψ') := by
    have hnn : 0 ≤ CTL * gradL2NormSq S ψ' := mul_nonneg hCTL hgr_ψ'
    have hadd := add_le_add h2 h3
    nlinarith [hadd, hnn]
  have hstep2 : gradL2NormSq S ψ' + S.l2NormSq ψ' ≤
      (Cmul + Bm ^ 2) * (gradL2NormSq S ψ + S.l2NormSq ψ) := by
    have hnn : 0 ≤ Bm ^ 2 * gradL2NormSq S ψ := mul_nonneg (sq_nonneg Bm) hgr_ψ
    have hadd := add_le_add h4 h5
    nlinarith [hadd, hnn]
  calc gradL2NormSq S (fun z => (κ_div z : ℂ) • φ z)
      ≤ Cdiv * (gradL2NormSq S φ + S.l2NormSq φ) := h1
    _ ≤ Cdiv * ((CTg + CTL) * (gradL2NormSq S ψ' + S.l2NormSq ψ')) :=
        mul_le_mul_of_nonneg_left hstep1 hCdiv
    _ ≤ Cdiv * ((CTg + CTL) * ((Cmul + Bm ^ 2) * (gradL2NormSq S ψ + S.l2NormSq ψ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep2 (add_nonneg hCTg hCTL)) hCdiv
    _ = K * (gradL2NormSq S ψ + S.l2NormSq ψ) := by dsimp only [K]; ring

end GradBound

section AdjointQ1Bound

/-- Multiplication by a smooth compactly supported chart function is bounded in `chartH1Energy`. -/
private lemma chartH1Energy_mul_le {n : ℕ} {ι : Type} [Fintype ι]
    {a : C87.ChartSpace n → ℂ} (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ι → C87.ChartSpace n → ℂ,
      (∀ b, ContDiff ℝ ∞ (v b) ∧ HasCompactSupport (v b)) →
      chartH1Energy (fun b y => a y * v b y) ≤ C * chartH1Energy v := by
  classical
  obtain ⟨B0, hB0, hB0_le⟩ := exists_norm_bound_nonneg ha_cd ha_cs
  have hda := fun μ : Fin (2 * n) => exists_norm_bound_nonneg (contDiff_partialChart μ ha_cd)
    (hasCompactSupport_partialChart μ ha_cs)
  choose B1 hB1 hB1_le using hda
  let B1s : ℝ := ∑ μ : Fin (2 * n), B1 μ
  have hB1s : 0 ≤ B1s := Finset.sum_nonneg fun μ _ => hB1 μ
  have hB1_le_s : ∀ μ, B1 μ ≤ B1s := fun μ =>
    Finset.single_le_sum (f := B1) (fun μ _ => hB1 μ) (Finset.mem_univ μ)
  let C : ℝ := 2 * B0 ^ 2 + (2 * n : ℝ) * (2 * B1s ^ 2) + B0 ^ 2
  refine ⟨C, by positivity, fun v hv => ?_⟩
  have hcomp : ∀ b : ι,
      (∑ μ : Fin (2 * n), normSqH (C87.partialChart μ (fun y => a y * v b y))) +
          normSqH (fun y => a y * v b y) ≤
        C * ((∑ μ : Fin (2 * n), normSqH (C87.partialChart μ (v b))) + normSqH (v b)) := by
    intro b
    have hvb_mem := memLp_halfSpace_of_contDiff (hv b).1 (hv b).2
    have h0 : normSqH (fun y => a y * v b y) ≤ B0 ^ 2 * normSqH (v b) :=
      normSqH_bdd_mul_le hB0 hB0_le hvb_mem
    have hμ : ∀ μ : Fin (2 * n),
        normSqH (C87.partialChart μ (fun y => a y * v b y)) ≤
          2 * B0 ^ 2 * normSqH (C87.partialChart μ (v b)) + 2 * B1s ^ 2 * normSqH (v b) := by
      intro μ
      have hdv_mem := memLp_halfSpace_of_contDiff (contDiff_partialChart μ (hv b).1)
        (hasCompactSupport_partialChart μ (hv b).2)
      have heq : ∀ y : C87.ChartSpace n, y.2 < 0 →
          C87.partialChart μ (fun w => a w * v b w) y =
            a y * C87.partialChart μ (v b) y + C87.partialChart μ a y * v b y := by
        intro y _
        have hfa := (ha_cd.differentiable (by simp) y).hasFDerivAt
        have hfv := ((hv b).1.differentiable (by simp) y).hasFDerivAt
        unfold C87.partialChart
        change fderiv ℝ (a * v b) y (C87.chartBasisVec n μ) = _
        rw [(hfa.mul hfv).fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
        ring
      rw [normSqH_congr_halfSpace heq]
      have hm1 := memLp_halfSpace_of_contDiff (ha_cd.mul (contDiff_partialChart μ (hv b).1))
        ha_cs.mul_right
      have hm2 := memLp_halfSpace_of_contDiff ((contDiff_partialChart μ ha_cd).mul (hv b).1)
        (hasCompactSupport_partialChart μ ha_cs).mul_right
      have hadd := normSqH_add_le hm1 hm2
      have h1 := normSqH_bdd_mul_le hB0 hB0_le hdv_mem
      have h2 := normSqH_bdd_mul_le (hB1 μ) (hB1_le μ) hvb_mem
      have hB1sq : B1 μ ^ 2 ≤ B1s ^ 2 := pow_le_pow_left₀ (hB1 μ) (hB1_le_s μ) 2
      have h2' : B1 μ ^ 2 * normSqH (v b) ≤ B1s ^ 2 * normSqH (v b) :=
        mul_le_mul_of_nonneg_right hB1sq (normSqH_nonneg _)
      linarith
    have hsumμ : (∑ μ : Fin (2 * n), normSqH (C87.partialChart μ (fun y => a y * v b y))) ≤
        2 * B0 ^ 2 * (∑ μ : Fin (2 * n), normSqH (C87.partialChart μ (v b))) +
          (2 * n : ℝ) * (2 * B1s ^ 2) * normSqH (v b) := by
      calc _ ≤ ∑ μ : Fin (2 * n),
            (2 * B0 ^ 2 * normSqH (C87.partialChart μ (v b)) + 2 * B1s ^ 2 * normSqH (v b)) :=
            Finset.sum_le_sum fun μ _ => hμ μ
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have hS0 : 0 ≤ ∑ μ : Fin (2 * n), normSqH (C87.partialChart μ (v b)) :=
      Finset.sum_nonneg fun _ _ => normSqH_nonneg _
    have hv0 := normSqH_nonneg (v b)
    set s1 : ℝ := ∑ μ : Fin (2 * n), normSqH (C87.partialChart μ (fun y => a y * v b y))
    set s2 : ℝ := normSqH (fun y => a y * v b y)
    set t1 : ℝ := ∑ μ : Fin (2 * n), normSqH (C87.partialChart μ (v b))
    set t2 : ℝ := normSqH (v b)
    clear_value s1 s2 t1 t2
    dsimp only [C]
    have hnn1 : 0 ≤ ((2 * n : ℝ) * (2 * B1s ^ 2) + B0 ^ 2) * t1 :=
      mul_nonneg (by positivity) hS0
    have hnn2 : 0 ≤ 2 * B0 ^ 2 * t2 := mul_nonneg (by positivity) hv0
    nlinarith [hsumμ, h0, hnn1, hnn2]
  unfold chartH1Energy
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => hcomp b

open Classical in
/-- Any form `Φ ∈ DpqW9 S sys.Uc p q` whose chart coefficients agree on `H_-` with a smooth
compactly supported `G_Φ` supported in `tsupport χtd` satisfies `Q₁(Φ) ≤ C * chartH1Energy G_Φ`,
with `C` independent of `Φ` and `G_Φ`. -/
private lemma q1Diag_le_chartH1Energy_of_dpq {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) :
    let χtd : C87.ChartSpace n → ℝ := fun y => if y ∈ sys.Ψ '' sys.Uc then χ (sys.Ψinv y) else 0
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Φ : PQForm n p q,
      Φ ∈ C83.W9.DpqW9 S sys.Uc p q →
      ∀ G_Φ : FormIdx n p q → C87.ChartSpace n → ℂ,
        (∀ b, ContDiff ℝ ∞ (G_Φ b) ∧ HasCompactSupport (G_Φ b)) →
        (∀ b (y : C87.ChartSpace n), y.2 < 0 → G_Φ b y = C83.W9.tildeCoeff sys Φ b.1 b.2 y) →
        (∀ b (y : C87.ChartSpace n), y ∉ tsupport χtd → G_Φ b y = 0) →
        S.Q1Diag Φ ≤ C * chartH1Energy G_Φ := by
  classical
  intro χtd
  obtain ⟨data, hD1T_uc, hD1Z_uc, hD2T_uc, hD2Z_uc, _, _, hq1_chart⟩ :=
    BoundaryCoords.q1_chart_expression S sys hp hqn
  obtain ⟨hχtd_cd, hχtd_cs, _⟩ := contDiff_cutoff_chart sys hU_sub hχ_cd hχ_cs hχ_sub
  let Ky : Set (C87.ChartSpace n) := sys.Ψ '' tsupport χ
  have hKy_comp : IsCompact Ky :=
    hχ_cs.isCompact.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono (hχ_sub.trans hU_sub))
  have hKy_sub_img : Ky ⊆ sys.Ψ '' sys.Uc := Set.image_mono (hχ_sub.trans hU_sub)
  have hχtd_ts_Ky : tsupport χtd ⊆ Ky := closure_minimal (fun y hy => by
    by_contra hnot; apply hy
    dsimp only [χtd]; split_ifs with hyUc
    · exact image_eq_zero_of_notMem_tsupport fun hm => hnot ⟨sys.Ψinv y, hm, sys.right_inv hyUc⟩
    · rfl) hKy_comp.isClosed
  have hχtd_ts_img : tsupport χtd ⊆ sys.Ψ '' sys.Uc := hχtd_ts_Ky.trans hKy_sub_img
  obtain ⟨η₁, hη₁_cd, hη₁_cs, hη₁_sub, hη₁_bdd, hη₁_one⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact hKy_comp sys.isOpen_image
      hKy_sub_img
  have hη₁_ts : ∀ y ∈ tsupport χtd, η₁ y = 1 := fun y hy => hη₁_one y (hχtd_ts_Ky hy)
  let κtd_fn : C87.ChartSpace n → ℝ := fun y =>
    if y ∈ sys.Ψ '' sys.Uc then η₁ y * sys.tildeKappa y else 0
  have hκ_c_lift := contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs
    hη₁_sub (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa)
  have hκ_fn_eq : κtd_fn = fun y => (if y ∈ sys.Ψ '' sys.Uc then
      (η₁ y : ℂ) * (sys.tildeKappa y : ℂ) else 0).re := by
    funext y; dsimp only [κtd_fn]; split_ifs
    · rw [← Complex.ofReal_mul, Complex.ofReal_re]
    · exact Complex.zero_re.symm
  have hκ_cd : ContDiff ℝ ∞ κtd_fn := hκ_fn_eq ▸ Complex.reCLM.contDiff.comp hκ_c_lift.1
  have hκ_cs : HasCompactSupport κtd_fn := hκ_fn_eq ▸ hκ_c_lift.2.1.comp_left Complex.zero_re
  have hκC_cd : ContDiff ℝ ∞ (fun z => (κtd_fn z : ℂ)) := Complex.ofRealCLM.contDiff.comp hκ_cd
  have hκC_cs : HasCompactSupport (fun z => (κtd_fn z : ℂ)) :=
    hκ_cs.comp_left Complex.ofReal_zero
  have hκ_nn : ∀ y, 0 ≤ κtd_fn y := fun y => by
    dsimp only [κtd_fn]; split_ifs with hyUc
    · exact mul_nonneg (hη₁_bdd y).1 (sys.tildeKappa_pos hyUc).le
    · exact le_rfl
  have hκ_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → κtd_fn y = η₁ y * sys.tildeKappa y := fun y hyUc => by
    dsimp only [κtd_fn]; simp only [hyUc, ↓reduceIte]
  obtain ⟨κ_max_raw, hκ_bdd_raw⟩ := hκ_cs.exists_bound_of_continuous hκ_cd.continuous
  let κ_max : ℝ := max κ_max_raw 0
  have hκmax0 : 0 ≤ κ_max := le_max_right _ _
  have hκ_bdd : ∀ y, |κtd_fn y| ≤ κ_max := fun y => by
    have h1 := hκ_bdd_raw y
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  let atd : C87.ChartSpace n → ℂ := fun y =>
    if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * (sys.aFn y : ℂ) else 0
  have hatd_lift := contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs
    hη₁_sub (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn)
  have hatd_cd : ContDiff ℝ ∞ atd := hatd_lift.1
  have hatd_cs : HasCompactSupport atd := hatd_lift.2.1
  have hatd_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → atd y = (η₁ y : ℂ) * (sys.aFn y : ℂ) :=
    fun y hyUc => by dsimp only [atd]; simp only [hyUc, ↓reduceIte]
  let D1Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ :=
    fun i y a' b => if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * data.D1Tan i y a' b else 0
  let D1Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ :=
    fun y a' b => if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * data.D1Zero y a' b else 0
  let D2Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
    fun i y a'' b => if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * data.D2Tan i y a'' b else 0
  let D2Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
    fun y a'' b => if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * data.D2Zero y a'' b else 0
  have hD1T_p := fun i a' b => contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl
    hη₁_cd hη₁_cs hη₁_sub (hD1T_uc i a' b)
  have hD1Z_p := fun a' b => contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl
    hη₁_cd hη₁_cs hη₁_sub (hD1Z_uc a' b)
  have hD2T_p := fun i a'' b => contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl
    hη₁_cd hη₁_cs hη₁_sub (hD2T_uc i a'' b)
  have hD2Z_p := fun a'' b => contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl
    hη₁_cd hη₁_cs hη₁_sub (hD2Z_uc a'' b)
  have hD1T_sm : ∀ i y, y ∈ sys.Ψ '' sys.Uc → D1Tantd i y = (η₁ y : ℂ) • data.D1Tan i y :=
    fun i y hy => by ext a' b; dsimp only [D1Tantd]; simp [hy]
  have hD1Z_sm : ∀ y, y ∈ sys.Ψ '' sys.Uc → D1Zerotd y = (η₁ y : ℂ) • data.D1Zero y :=
    fun y hy => by ext a' b; dsimp only [D1Zerotd]; simp [hy]
  have hD2T_sm : ∀ i y, y ∈ sys.Ψ '' sys.Uc → D2Tantd i y = (η₁ y : ℂ) • data.D2Tan i y :=
    fun i y hy => by ext a'' b; dsimp only [D2Tantd]; simp [hy]
  have hD2Z_sm : ∀ y, y ∈ sys.Ψ '' sys.Uc → D2Zerotd y = (η₁ y : ℂ) • data.D2Zero y :=
    fun y hy => by ext a'' b; dsimp only [D2Zerotd]; simp [hy]
  obtain ⟨C1, hC1, hev1⟩ := normSqH_evalFirstOrderOp_le S.hn atd hatd_cd hatd_cs data.S1
    D1Tantd D1Zerotd (fun i a' b => (hD1T_p i a' b).1) (fun i a' b => (hD1T_p i a' b).2.1)
    (fun a' b => (hD1Z_p a' b).1) (fun a' b => (hD1Z_p a' b).2.1)
  obtain ⟨C2, hC2, hev2⟩ := normSqH_evalFirstOrderOp_le S.hn atd hatd_cd hatd_cs data.S2
    D2Tantd D2Zerotd (fun i a'' b => (hD2T_p i a'' b).1) (fun i a'' b => (hD2T_p i a'' b).2.1)
    (fun a'' b => (hD2Z_p a'' b).1) (fun a'' b => (hD2Z_p a'' b).2.1)
  let N1 : ℝ := Fintype.card (FormIdx n p (q + 1))
  let N2 : ℝ := Fintype.card (FormIdx n p (q - 1))
  refine ⟨κ_max * (N1 * C1 + N2 * C2 + 1), by positivity, fun Φ hΦ_dpq G_Φ hGΦ hΦ_tc_eq hGΦ_out => ?_⟩
  have hΦ_dom : Φ ∈ C83.W9.DomQ S p q :=
    smoothDomQ_subset_domQ hp hqn (dpqW9_subset_smoothDomQ sys Set.Subset.rfl hΦ_dpq)
  have hQ1Diag_Φ : S.Q1Diag Φ = (S.Q1 Φ Φ).re := q1Diag_eq_q1_re_of_domQ S hq1 hΦ_dom
  have hQ1_Φ_eq := q1_tanBessel_Q1_Φ_eq sys χtd η₁ κtd_fn hκC_cd hκC_cs hχtd_ts_img hη₁_ts
    hκ_def atd hatd_cd hatd_cs hatd_def data D1Tantd D1Zerotd
    (fun i a' b => (hD1T_p i a' b).1) (fun i a' b => (hD1T_p i a' b).2.1)
    (fun a' b => (hD1Z_p a' b).1) (fun a' b => (hD1Z_p a' b).2.1) D2Tantd D2Zerotd
    (fun i a'' b => (hD2T_p i a'' b).1) (fun i a'' b => (hD2T_p i a'' b).2.1)
    (fun a'' b => (hD2Z_p a'' b).1) (fun a'' b => (hD2Z_p a'' b).2.1)
    hD1T_sm hD1Z_sm hD2T_sm hD2Z_sm Φ hΦ_dpq hq1_chart G_Φ hGΦ hΦ_tc_eq hGΦ_out
  have hE1_mem : ∀ a', MemLp (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a') 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun a' => by
    obtain ⟨h1, h2⟩ := evalFirstOrderOp_contDiff_hasCompactSupport S.hn atd hatd_cd hatd_cs
      data.S1 D1Tantd D1Zerotd (fun i a' b => (hD1T_p i a' b).1)
      (fun i a' b => (hD1T_p i a' b).2.1) (fun a' b => (hD1Z_p a' b).1)
      (fun a' b => (hD1Z_p a' b).2.1) G_Φ hGΦ a'
    exact memLp_halfSpace_of_contDiff h1 h2
  have hE2_mem : ∀ a'', MemLp (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'') 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun a'' => by
    obtain ⟨h1, h2⟩ := evalFirstOrderOp_contDiff_hasCompactSupport S.hn atd hatd_cd hatd_cs
      data.S2 D2Tantd D2Zerotd (fun i a'' b => (hD2T_p i a'' b).1)
      (fun i a'' b => (hD2T_p i a'' b).2.1) (fun a'' b => (hD2Z_p a'' b).1)
      (fun a'' b => (hD2Z_p a'' b).2.1) G_Φ hGΦ a''
    exact memLp_halfSpace_of_contDiff h1 h2
  set EΦ := chartH1Energy G_Φ with hEΦ
  have hsum1 : (∑ a' : FormIdx n p (q + 1), (∫ y in C83.W9.HalfSpaceOpen n,
      (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a' y *
        starRingEnd ℂ (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a' y)) *
        (κtd_fn y : ℂ) ∂volume).re) ≤ N1 * (κ_max * (C1 * EΦ)) := by
    calc _ ≤ ∑ _a' : FormIdx n p (q + 1), κ_max * (C1 * EΦ) := Finset.sum_le_sum fun a' _ =>
          (re_integral_mul_conj_weight_le hκC_cd hκC_cs hκ_nn hκ_bdd (hE1_mem a')).trans
            (mul_le_mul_of_nonneg_left (hev1 G_Φ hGΦ a') hκmax0)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum2 : (∑ a'' : FormIdx n p (q - 1), (∫ y in C83.W9.HalfSpaceOpen n,
      (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'' y *
        starRingEnd ℂ (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'' y)) *
        (κtd_fn y : ℂ) ∂volume).re) ≤ N2 * (κ_max * (C2 * EΦ)) := by
    calc _ ≤ ∑ _a'' : FormIdx n p (q - 1), κ_max * (C2 * EΦ) := Finset.sum_le_sum fun a'' _ =>
          (re_integral_mul_conj_weight_le hκC_cd hκC_cs hκ_nn hκ_bdd (hE2_mem a'')).trans
            (mul_le_mul_of_nonneg_left (hev2 G_Φ hGΦ a'') hκmax0)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum3 : (∑ b : FormIdx n p q, (∫ y in C83.W9.HalfSpaceOpen n,
      (G_Φ b y * starRingEnd ℂ (G_Φ b y)) * (κtd_fn y : ℂ) ∂volume).re) ≤ κ_max * EΦ := by
    calc _ ≤ ∑ b : FormIdx n p q, κ_max *
          ((∑ μ : Fin (2 * n), normSqH (C87.partialChart μ (G_Φ b))) + normSqH (G_Φ b)) :=
          Finset.sum_le_sum fun b _ =>
            (re_integral_mul_conj_weight_le hκC_cd hκC_cs hκ_nn hκ_bdd
              (memLp_halfSpace_of_contDiff (hGΦ b).1 (hGΦ b).2)).trans
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
                (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)) hκmax0)
      _ = κ_max * EΦ := by rw [hEΦ, chartH1Energy, Finset.mul_sum]
  rw [hQ1Diag_Φ, hQ1_Φ_eq]
  have hfin : N1 * (κ_max * (C1 * EΦ)) + N2 * (κ_max * (C2 * EΦ)) + κ_max * EΦ =
      κ_max * (N1 * C1 + N2 * C2 + 1) * EΦ := by ring
  linarith

private lemma real_mul_add_q1_chain {CQ Cκ CT C1 Cmul Bm Eadj Eφ EG gψ' lψ' gψ lψ Qψ : ℝ}
    (hCQ : 0 ≤ CQ) (hCκ : 0 ≤ Cκ) (hCT : 0 ≤ CT) (hC1 : 0 ≤ C1) (hCmul : 0 ≤ Cmul)
    (hgr : 0 ≤ gψ) (hl2 : lψ ≤ Qψ)
    (h1 : Eadj ≤ Cκ * Eφ) (h2 : Eφ ≤ CT * EG) (h3 : EG ≤ C1 * (gψ' + lψ'))
    (h4 : gψ' ≤ Cmul * (gψ + lψ)) (h5 : lψ' ≤ Bm ^ 2 * lψ) :
    CQ * Eadj ≤ CQ * Cκ * CT * C1 * (Cmul + Bm ^ 2) * (Qψ + gψ) := by
  have hle1 : gψ' + lψ' ≤ (Cmul + Bm ^ 2) * (gψ + lψ) := by
    have hnn : 0 ≤ Bm ^ 2 * gψ := mul_nonneg (sq_nonneg Bm) hgr
    nlinarith
  have hle2 : gψ' + lψ' ≤ (Cmul + Bm ^ 2) * (Qψ + gψ) :=
    hle1.trans (mul_le_mul_of_nonneg_left (by linarith) (add_nonneg hCmul (sq_nonneg Bm)))
  calc CQ * Eadj
      ≤ CQ * (Cκ * Eφ) := mul_le_mul_of_nonneg_left h1 hCQ
    _ ≤ CQ * (Cκ * (CT * EG)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hCκ) hCQ
    _ ≤ CQ * (Cκ * (CT * (C1 * (gψ' + lψ')))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hCT) hCκ) hCQ
    _ ≤ CQ * (Cκ * (CT * (C1 * ((Cmul + Bm ^ 2) * (Qψ + gψ))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle2 hC1) hCT) hCκ) hCQ
    _ = CQ * Cκ * CT * C1 * (Cmul + Bm ^ 2) * (Qψ + gψ) := by ring

/-- (F2*) Fixed-`δ` `H¹ → Q₁` bound for `T* = tanBesselMetricAdjoint S sys r δ m χ` on
`SmoothDomQ`: `Q₁(T* ψ) ≤ C (Q₁(ψ) + ‖∇ψ‖²)`. -/
theorem tanBesselMetricAdjoint_q1_bound {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ ∈ SmoothDomQ S p q,
      S.Q1Diag (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ ψ) ≤
        C * (S.Q1Diag ψ + gradL2NormSq S ψ) := by
  classical
  have hm0 : r ≤ (2 * m : ℝ) := by linarith
  obtain ⟨κ_mul, κ_div, hκm_cd, hκm_cs, -, hκd_cd, hκd_cs, hκd_sub, hadj_eq⟩ :=
    exists_tanBesselMetricAdjoint_eq_conj (p := p) (q := q) S sys hU hU_sub hχ_cd hχ_cs hχ_sub r δ m
  obtain ⟨χ₁, hχ₁_cd, hχ₁_cs, hχ₁_sub, _, V, _, hχV, hχ₁_eq1⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff hχ_cs.isCompact hU hχ_sub
  have hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1 := fun z hz => hχ₁_eq1 z (hχV hz)
  let χtd : C87.ChartSpace n → ℝ := fun y => if y ∈ sys.Ψ '' sys.Uc then χ (sys.Ψinv y) else 0
  obtain ⟨hχtd_cd, hχtd_cs, _⟩ := contDiff_cutoff_chart sys hU_sub hχ_cd hχ_cs hχ_sub
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  let Ky : Set (C87.ChartSpace n) := sys.Ψ '' tsupport χ
  have hKy_comp : IsCompact Ky :=
    hχ_cs.isCompact.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono (hχ_sub.trans hU_sub))
  have hKy_sub_img : Ky ⊆ sys.Ψ '' sys.Uc := Set.image_mono (hχ_sub.trans hU_sub)
  have hχtd_ts_Ky : tsupport χtd ⊆ Ky := closure_minimal (fun y hy => by
    by_contra hnot; apply hy
    dsimp only [χtd]; split_ifs with hyUc
    · exact image_eq_zero_of_notMem_tsupport fun hm => hnot ⟨sys.Ψinv y, hm, sys.right_inv hyUc⟩
    · rfl) hKy_comp.isClosed
  have hχtd_ts_img : tsupport χtd ⊆ sys.Ψ '' sys.Uc := hχtd_ts_Ky.trans hKy_sub_img
  obtain ⟨η₁, hη₁_cd, hη₁_cs, hη₁_sub, _, hη₁_one⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact hKy_comp sys.isOpen_image
      hKy_sub_img
  have hη₁_ts : ∀ y ∈ tsupport χtd, η₁ y = 1 := fun y hy => hη₁_one y (hχtd_ts_Ky hy)
  let κtd_fn : C87.ChartSpace n → ℝ := fun y =>
    if y ∈ sys.Ψ '' sys.Uc then η₁ y * sys.tildeKappa y else 0
  let κtd_inv : C87.ChartSpace n → ℝ := fun y =>
    if y ∈ sys.Ψ '' sys.Uc then η₁ y * (sys.tildeKappa y)⁻¹ else 0
  have hκ_c_lift := contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs
    hη₁_sub (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa)
  have hκ_fn_eq : κtd_fn = fun y => (if y ∈ sys.Ψ '' sys.Uc then
      (η₁ y : ℂ) * (sys.tildeKappa y : ℂ) else 0).re := by
    funext y; dsimp only [κtd_fn]; split_ifs
    · rw [← Complex.ofReal_mul, Complex.ofReal_re]
    · exact Complex.zero_re.symm
  have hκ_cd : ContDiff ℝ ∞ κtd_fn := hκ_fn_eq ▸ Complex.reCLM.contDiff.comp hκ_c_lift.1
  have hκ_cs : HasCompactSupport κtd_fn := hκ_fn_eq ▸ hκ_c_lift.2.1.comp_left Complex.zero_re
  have hκC_cd : ContDiff ℝ ∞ (fun z => (κtd_fn z : ℂ)) := Complex.ofRealCLM.contDiff.comp hκ_cd
  have hκC_cs : HasCompactSupport (fun z => (κtd_fn z : ℂ)) :=
    hκ_cs.comp_left Complex.ofReal_zero
  have hχtd_in : ∀ y ∈ sys.Ψ '' sys.Uc, χtd y = χ (sys.Ψinv y) := fun y hyUc => by
    dsimp only [χtd]; simp only [hyUc, ↓reduceIte]
  have hχtd_out : ∀ y, y ∉ sys.Ψ '' sys.Uc → χtd y = 0 := fun y hyUc => by
    dsimp only [χtd]; simp only [hyUc, ↓reduceIte]
  have hκ_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → κtd_fn y = η₁ y * sys.tildeKappa y := fun y hyUc => by
    dsimp only [κtd_fn]; simp only [hyUc, ↓reduceIte]
  have hκi_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → κtd_inv y = η₁ y * (sys.tildeKappa y)⁻¹ :=
    fun y hyUc => by dsimp only [κtd_inv]; simp only [hyUc, ↓reduceIte]
  -- chart pushforward of `κ_div`
  let κd_real : C87.ChartSpace n → ℝ := fun y =>
    if y ∈ sys.Ψ '' sys.Uc then κ_div (sys.Ψinv y) else 0
  obtain ⟨hκdr_cd, hκdr_cs, _⟩ := contDiff_cutoff_chart sys hU_sub hκd_cd hκd_cs hκd_sub
  let κd_chart : C87.ChartSpace n → ℂ := fun y => (κd_real y : ℂ)
  have hκdc_cd : ContDiff ℝ ∞ κd_chart := Complex.ofRealCLM.contDiff.comp hκdr_cd
  have hκdc_cs : HasCompactSupport κd_chart := hκdr_cs.comp_left Complex.ofReal_zero
  -- uniform constants
  obtain ⟨CQ, hCQ, hQb⟩ := q1Diag_le_chartH1Energy_of_dpq (p := p) (q := q) S sys hp hq1 hqn hU_sub
    hχ_cd hχ_cs hχ_sub
  obtain ⟨Cκ, hCκ, hκb⟩ := chartH1Energy_mul_le (ι := FormIdx n p q) hκdc_cd hκdc_cs
  obtain ⟨CT, hCT, hTb⟩ := chartH1Energy_T_tan_le (ι := FormIdx n p q) r m hm0 hδ hχtd_cd hχtd_cs
  obtain ⟨C1, hC1, h1⟩ := chartH1Energy_lift_le (p := p) (q := q) S sys hχ₁_cd hχ₁_cs
    (hχ₁_sub.trans hU_sub)
  obtain ⟨Cmul, hCmul, hmul⟩ := gradL2NormSq_real_smul_le (p := p) (q := q) S hκm_cd hκm_cs
  obtain ⟨Bm_raw, hBm_raw⟩ := hκm_cs.exists_bound_of_continuous hκm_cd.continuous
  let Bm : ℝ := max Bm_raw 0
  have hBm : ∀ z, |κ_mul z| ≤ Bm := fun z => by
    have h := hBm_raw z; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  let K : ℝ := CQ * Cκ * CT * C1 * (Cmul + Bm ^ 2)
  refine ⟨K, by positivity, fun ψ hψ => ?_⟩
  let ψ' : PQForm n p q := fun w => (κ_mul w : ℂ) • ψ w
  have hψ'_dom : ψ' ∈ SmoothDomQ S p q := smoothDomQ_smul_real hκm_cd hψ
  have hbcU : ∀ z ∈ frontier S.Ω ∩ U, C83.W9.VanishesNormalAt S z (ψ z) := fun z hz =>
    (BoundaryCoords.vanishesNormalIntrinsic_iff_vanishesNormalAt hz.1
      (sys.Uc_sub_Nhd (hU_sub hz.2)) (sys.Uc_sub_Vr (hU_sub hz.2)) _).1 (hψ.2 z hz.1)
  have hTs_dpq : CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ ψ ∈
      C83.W9.DpqW9 S sys.Uc p q :=
    C83.W9.DpqW9.mono hU_sub
      (CommutatorQ1.tanBesselMetricAdjoint_mem_dpq S sys hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm
        hψ.1 hq1 hqn hbcU)
  have hψ₁'_sm : C83.W9.SmoothOnClosureW9 S.Ω (fun z => (χ₁ z : ℂ) • ψ' z) :=
    smoothOnClosureW9_smul_real S hχ₁_cd hψ'_dom.1
  have hψ₁'_van : ∀ z : Cn n, z ∉ tsupport χ₁ → (fun z => (χ₁ z : ℂ) • ψ' z) z = 0 := fun z hz => by
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hG_ex := fun b : FormIdx n p q => q1_tildeCoeff_compact_schwartz_lift sys hU_sub
    hχ₁_cs.isCompact hχ₁_sub hψ₁'_sm hψ₁'_van b.1 b.2
  choose G hG_cd hG_cs hG_eq using hG_ex
  have hG : ∀ b, ContDiff ℝ ∞ (G b) ∧ HasCompactSupport (G b) := fun b => ⟨hG_cd b, hG_cs b⟩
  have hGφ_ex := fun b : FormIdx n p q =>
    q1_T_tan_ccInf_schwartz_lift r δ m hδ hm0 hχtd_cd hχtd_cs (hG b).1 (hG b).2
  choose G_φ hGφ_cd hGφ_cs hGφ_eq_T hGφ_out using hGφ_ex
  have hGφ : ∀ b, ContDiff ℝ ∞ (G_φ b) ∧ HasCompactSupport (G_φ b) :=
    fun b => ⟨hGφ_cd b, hGφ_cs b⟩
  let G_tot : FormIdx n p q → C87.ChartSpace n → ℂ := fun b y => (κtd_fn y : ℂ) * G_φ b y
  have hGt_cd : ∀ b, ContDiff ℝ ∞ (G_tot b) := fun b => hκC_cd.mul (hGφ_cd b)
  have hT_ex := fun b : FormIdx n p q =>
    q1_T_tan_ccInf_schwartz_lift r δ m hδ hm0 hχtd_cd hχtd_cs (hGt_cd b) hκC_cs.mul_right
  choose T_Gtot _ _ hTG_eq hTG_out using hT_ex
  obtain ⟨hφ_tc_eq, _⟩ := q1_tanBessel_chart_coeffs_match sys r δ m hδ hm0 χ χ₁ hχ_eq χtd η₁
    κtd_fn κtd_inv hχtd_in hχtd_out hχC_cd hχC_cs hχtd_ts_img hη₁_ts hκ_def hκi_def ψ' G G_φ
    G_tot T_Gtot (fun b => (hG b).1) hG_eq hGφ_eq_T hGt_cd (fun _ _ _ => rfl) hTG_eq hTG_out
  let G_adj : FormIdx n p q → C87.ChartSpace n → ℂ := fun b y => κd_chart y * G_φ b y
  have hGadj : ∀ b, ContDiff ℝ ∞ (G_adj b) ∧ HasCompactSupport (G_adj b) := fun b =>
    ⟨hκdc_cd.mul (hGφ_cd b), hκdc_cs.mul_right⟩
  have hGadj_out : ∀ b (y : C87.ChartSpace n), y ∉ tsupport χtd → G_adj b y = 0 := fun b y hy => by
    dsimp only [G_adj]; rw [hGφ_out b y hy, mul_zero]
  have hGadj_eq : ∀ b (y : C87.ChartSpace n), y.2 < 0 →
      G_adj b y = C83.W9.tildeCoeff sys (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ ψ) b.1 b.2 y := by
    intro b y hy
    rw [hadj_eq ψ]
    dsimp only [G_adj, κd_chart, κd_real]
    by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
    · simp only [hyUc, ↓reduceIte]
      rw [hφ_tc_eq b y hy]
      dsimp only [C83.W9.tildeCoeff]
      simp only [hyUc, hy.le, and_self, ↓reduceIte]
      change (κ_div (sys.Ψinv y) : ℂ) *
          (C87.frameCoeff (fun a => sys.L a (sys.Ψinv y))
            (TangentialBesselOp.locFormTanBessel S sys r δ m χ ψ' (sys.Ψinv y))).coeff b.1 b.2 =
        (C87.frameCoeff (fun a => sys.L a (sys.Ψinv y))
          ((κ_div (sys.Ψinv y) : ℂ) •
            TangentialBesselOp.locFormTanBessel S sys r δ m χ ψ' (sys.Ψinv y))).coeff b.1 b.2
      rw [C87.frameCoeff_smul, FormFiber.coeff_smul]
    · simp only [hyUc, ↓reduceIte, Complex.ofReal_zero, zero_mul]
      dsimp only [C83.W9.tildeCoeff]
      simp only [hyUc, false_and, ↓reduceIte]
  have hQ := hQb _ hTs_dpq G_adj hGadj hGadj_eq hGadj_out
  have hEadj := hκb G_φ hGφ
  have hEφ := hTb G G_φ hG hGφ_eq_T
  have hEG := h1 ψ' hψ'_dom.1 G hG hG_eq
  have hψ_l2 : C83.W9.MemL2Form S ψ :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuousOn_closure hψ.1.continuousOn
  have h4 := hmul ψ hψ.1
  have h5 : S.l2NormSq ψ' ≤ Bm ^ 2 * S.l2NormSq ψ := l2NormSq_real_smul_le' hκm_cd.continuous hBm hψ_l2
  exact hQ.trans (real_mul_add_q1_chain hCQ hCκ hCT hC1 hCmul
    (gradL2NormSq_nonneg S ψ) (l2NormSq_le_Q1Diag S ψ) hEadj hEφ hEG h4 h5)

end AdjointQ1Bound

/-- Headline fixed-`δ` package combining the gradient bound for `T`, `SmoothDomQ` preservation for
`T*` (K1a'), the `H¹ → Q₁` bound for `T*` (F2*), and the gradient bound for `T*`. -/
theorem tanBessel_fixedDelta_h1_grad_package {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ ψ ∈ SmoothDomQ S p q,
      gradL2NormSq S (TangentialBesselOp.locFormTanBessel S sys r δ m χ ψ) ≤
        C * (gradL2NormSq S ψ + S.l2NormSq ψ)) ∧
    (∀ u ∈ SmoothDomQ S p q,
      CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ u ∈ SmoothDomQ S p q) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ ψ ∈ SmoothDomQ S p q,
      S.Q1Diag (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ ψ) ≤
        C * (S.Q1Diag ψ + gradL2NormSq S ψ)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ ψ ∈ SmoothDomQ S p q,
      gradL2NormSq S (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ ψ) ≤
        C * (gradL2NormSq S ψ + S.l2NormSq ψ)) :=
  ⟨locFormTanBessel_grad_bound S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ,
   fun _ hu => tanBesselMetricAdjoint_mem_smoothDomQ S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm hu,
   tanBesselMetricAdjoint_q1_bound S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ,
   tanBesselMetricAdjoint_grad_bound S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ⟩

end Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaGrad
