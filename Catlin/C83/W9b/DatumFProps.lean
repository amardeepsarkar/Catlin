import Catlin.C83.W9b.Small
import Catlin.C83.W9b.DatumF
import Catlin.C83.W9c.AmpConstants
import Catlin.Standard.DbarTheory.W9Friedrichs

set_option autoImplicit false

open Catlin
open scoped ContDiff

namespace Catlin.C83.W9

/-- [c83:aux:W9-F-lem] Smoothness on `Ω`, `∂̄`-closedness, vanishing on `{z ∈ Ω : ‖z' - w'_σ‖ > c' σ} ⊇ S_σ ∩ Ω`, and `L²_g` norm bound `‖F_σ‖_g ≤ C_F σ^{-2q} δ^{-2}` for the Cauchy datum `F_σ`. -/
theorem datumFProps {n p q : ℕ} (fs : familyStanding n p q) {σ : ℝ} (hσ : small fs σ)
    {lamPlus : ℝ} (hlam_pos : 0 < lamPlus)
    (hlam_upper : ∀ u : PQForm n p q,
      (MemL2Form fs.st.S u ↔ MemEuclidL2Form fs.st.S u) ∧
      (MeasureTheory.AEStronglyMeasurable u (MeasureTheory.volume.restrict fs.st.S.Ω) →
        fs.st.S.l2Norm u ≤ lamPlus * fs.st.S.euclidL2Norm u))
    {h : Cn n → ℂ}
    (hh_holo : DifferentiableOn ℂ h fs.st.S.Ω)
    (hh_mem : MeasureTheory.MemLp h 2 (MeasureTheory.volume.restrict fs.st.S.Ω)) :
    let CBeta : ℝ :=
      constCChi * (8 * fs.st.Cr / fs.st.cStar) * (8 * fs.st.Cr / (3 * fs.st.cStar))
    let Ch : ℝ :=
      (1 / 3 : ℝ) * Real.sqrt (unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2) +
        (2 * fs.st.S.D) ^ (n - 1) * (1 + fs.st.S.D ^ 2) *
          Real.sqrt ((2 : ℝ) ^ (2 * n - 2) * unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2) *
          CBeta
    let CF : ℝ := lamPlus * (2 * constCChi / fs.r1 ^ 2) ^ q * Ch
    (fs.st.S.scalarEuclidL2Norm h ≤ Ch * (fs.delta σ) ^ (-2 : ℝ) →
      ContDiffOn ℝ ∞ (datumF fs σ h) fs.st.S.Ω ∧
      (∀ z ∈ fs.st.S.Ω, fs.st.S.dbar (datumF fs σ h) z = 0) ∧
      IsWeakDbar fs.st.S (datumF fs σ h) 0 ∧
      fs.shellS σ ∩ fs.st.S.Ω ⊆
        {z ∈ fs.st.S.Ω | fs.cPrime * σ < ‖projPrime q z - fs.wPrime σ‖} ∧
      (∀ z ∈ fs.st.S.Ω, fs.cPrime * σ < ‖projPrime q z - fs.wPrime σ‖ →
        datumF fs σ h z = 0) ∧
      fs.st.S.l2Norm (datumF fs σ h) ≤
        CF * σ ^ (-(2 * (q : ℝ))) * (fs.delta σ) ^ (-2 : ℝ)) := by
  dsimp only
  intro hh_norm
  set F : PQForm n p q := datumF fs σ h
  set M : ℝ := (2 * constCChi / (fs.r1 ^ 2 * σ ^ 2)) ^ q
  have hCchi : 0 < constCChi := constCChi_pos
  have hM_nonneg : 0 ≤ M := by
    have h1 : 0 < fs.r1 := fs.r1_pos
    have h2 : 0 < σ := hσ.σ_pos
    positivity
  -- Step 1 (`c83:aux:W9-F-lem` Step 1): `α_j` is `C^∞(ℂⁿ)`.
  have step1 : ∀ j : Fin q, ContDiff ℝ ∞ (fs.alphaForm σ j) := fun j =>
    contDiff_datumAlpha fs.r1_pos (fs.wSigma σ) σ (Fin.castLE fs.st.hq_le j)
  -- Step 4 (`c83:aux:W9-F-lem` Step 4): `‖F_σ(z)‖ ≤ ‖h(z)‖ (2 C_χ / (r₁² σ²))^q`.
  have step4 : ∀ z : Cn n, ‖F z‖ ≤ ‖h z‖ * M := fun z =>
    norm_datumF_le fs hσ.σ_pos h z
  -- Auxiliary `L²(Ω)` bounds for `h` and `F_σ`.
  have hh_sq_int : MeasureTheory.IntegrableOn (fun z => ‖h z‖ ^ 2) fs.st.S.Ω MeasureTheory.volume :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hh_mem.aestronglyMeasurable).mp hh_mem
  have hF_cd : ContDiffOn ℝ ∞ F fs.st.S.Ω :=
    contDiffOn_datumF_of_holo fs σ fs.st.S.isOpen_Ω hh_holo
  have hF_meas : MeasureTheory.AEStronglyMeasurable F
      (MeasureTheory.volume.restrict fs.st.S.Ω) :=
    hF_cd.continuousOn.aestronglyMeasurable fs.st.S.isOpen_Ω.measurableSet
  have hF_sq_int : MeasureTheory.IntegrableOn (fun z => ‖F z‖ ^ 2) fs.st.S.Ω MeasureTheory.volume := by
    refine (hh_sq_int.const_mul (M ^ 2)).mono'
      ((hF_cd.continuousOn.norm.pow 2).aestronglyMeasurable fs.st.S.isOpen_Ω.measurableSet) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsq : ‖F z‖ ^ 2 ≤ (‖h z‖ * M) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (step4 z) 2
    linarith [show (‖h z‖ * M) ^ 2 = M ^ 2 * ‖h z‖ ^ 2 by ring]
  have hF_euclid : MemEuclidL2Form fs.st.S F := ⟨hF_meas, hF_sq_int⟩
  -- Step 2 (`c83:aux:W9-F-lem` Step 2): `F_σ ∈ C^∞(Ω)`, `∂̄ F_σ = 0` on `Ω`, and `IsWeakDbar S F_σ 0`.
  have step2 : ContDiffOn ℝ ∞ F fs.st.S.Ω ∧
      (∀ z ∈ fs.st.S.Ω, fs.st.S.dbar F z = 0) ∧
      IsWeakDbar fs.st.S F 0 := by
    have hdbar0 : ∀ z ∈ fs.st.S.Ω, fs.st.S.dbar F z = 0 := fun z hz =>
      dbar_datumF_eq_zero_on_Ω fs σ hh_holo hz
    have hF_l2 : MemL2Form fs.st.S F := (hlam_upper F).1.mpr hF_euclid
    have hweak0 : IsWeakDbar fs.st.S F 0 := by
      refine ⟨hF_l2, MemL2Form.zero fs.st.S, fun I₀ J ψ hψ => ?_⟩
      have hF_coeff_c1 : ∀ K : MultiIdx n q, ContDiffOn ℝ 1 (PQForm.coeff F I₀ K) fs.st.S.Ω :=
        fun K => ((PQForm.contDiffOn_iff_coeff F fs.st.S.Ω).mp hF_cd I₀ K).of_le (by simp)
      have hF_coeff_lp : ∀ K : MultiIdx n q,
          MeasureTheory.MemLp (fs.st.S.Ω.indicator (PQForm.coeff F I₀ K)) 2
            MeasureTheory.volume :=
        (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff
          fs.st.S.isOpen_Ω).mp hF_euclid I₀
      have hcl_zero : ∀ (J' : MultiIdx n (q + 1)) {z : Cn n}, z ∈ fs.st.S.Ω →
          CConvexGromov.classicalDbarCoeff (PQForm.coeff F I₀) J' z = 0 := by
        intro J' z hz
        have hd1 : PQForm.coeff (fs.st.S.dbar F) I₀ J' z = 0 := by
          change FormFiber.coeff (fs.st.S.dbar F z) I₀ J' = 0
          rw [hdbar0 z hz, FormFiber.coeff_zero]
        have hd2 : PQForm.coeff (fs.st.S.dbar F) I₀ J' z =
            PQForm.coeff (C87.dbarCoord F) I₀ J' z := by
          change FormFiber.coeff (fs.st.S.dbar F z) I₀ J' =
            FormFiber.coeff (C87.dbarCoord F z) I₀ J'
          rw [fs.st.S.dbar_eq_dbarCoord_of_mem_open F hz]
        have hd3 : PQForm.coeff (C87.dbarCoord F) I₀ J' z =
            koszulSign p * CConvexGromov.classicalDbarCoeff (PQForm.coeff F I₀) J' z := by
          rw [C87.dbarCoord, PQForm.coeff_ofCoeff]
          simp [CConvexGromov.classicalDbarCoeff, dzbar_eq_dbarPartial]
        have hmul0 : koszulSign p * CConvexGromov.classicalDbarCoeff (PQForm.coeff F I₀) J' z = 0 :=
          hd3.symm.trans (hd2.symm.trans hd1)
        exact (mul_eq_zero.mp hmul0).resolve_left (by simp [koszulSign])
      have hd_ind0 : ∀ J' : MultiIdx n (q + 1),
          fs.st.S.Ω.indicator (CConvexGromov.classicalDbarCoeff (PQForm.coeff F I₀) J') = 0 := by
        intro J'
        funext z
        by_cases hz : z ∈ fs.st.S.Ω
        · simp [hz, hcl_zero J' hz]
        · simp [hz]
      have hweak_on := (Catlin.Standard.DbarTheory.isWeakDbarOn_of_contDiffOn
        fs.st.S.isOpen_Ω (PQForm.coeff F I₀) hF_coeff_c1 hF_coeff_lp
        (fun J' => by rw [hd_ind0 J']; exact MeasureTheory.MemLp.zero)).2.2 J ψ hψ
      have hlhs_cl : (∫ z in fs.st.S.Ω,
          CConvexGromov.classicalDbarCoeff (PQForm.coeff F I₀) J z * ψ z) = 0 := by
        have hzero_on : Set.EqOn
            (fun z => CConvexGromov.classicalDbarCoeff (PQForm.coeff F I₀) J z * ψ z)
            (fun _ => (0 : ℂ)) fs.st.S.Ω := fun z hz => by
          dsimp only
          rw [hcl_zero J hz, zero_mul]
        rw [MeasureTheory.setIntegral_congr_fun fs.st.S.isOpen_Ω.measurableSet hzero_on,
          MeasureTheory.integral_zero]
      rw [hlhs_cl] at hweak_on
      have hsum_zero : (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
          ∫ z in fs.st.S.Ω, PQForm.coeff F I₀ (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) =
          0 := by
        have hsum_eq : (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
            ∫ z in fs.st.S.Ω, PQForm.coeff F I₀ (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) =
            ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
              ∫ z in fs.st.S.Ω,
                PQForm.coeff F I₀ (MultiIdx.erase J k.1 k.2) z *
                  CConvexGromov.dbarPartial k.1 ψ z := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          refine MeasureTheory.setIntegral_congr_fun fs.st.S.isOpen_Ω.measurableSet fun z _ => ?_
          rw [dzbar_eq_dbarPartial]
        rw [hsum_eq]
        exact neg_eq_zero.mp hweak_on.symm
      have hlhs0 : (∫ z in fs.st.S.Ω, PQForm.coeff (0 : PQForm n p (q + 1)) I₀ J z * ψ z) = 0 := by
        have h0 : (fun z => PQForm.coeff (0 : PQForm n p (q + 1)) I₀ J z * ψ z) = fun _ => 0 :=
          funext fun _ => zero_mul _
        rw [h0, MeasureTheory.integral_zero]
      rw [hlhs0, hsum_zero, mul_zero, neg_zero]
    exact ⟨hF_cd, hdbar0, hweak0⟩
  -- Step 3 (`c83:aux:W9-F-lem` Step 3): `S_σ ∩ Ω ⊆ {z ∈ Ω : ‖z' - w'_σ‖ > c' σ}` and `F_σ = 0` there.
  have step3 : fs.shellS σ ∩ fs.st.S.Ω ⊆
        {z ∈ fs.st.S.Ω | fs.cPrime * σ < ‖projPrime q z - fs.wPrime σ‖} ∧
      (∀ z ∈ fs.st.S.Ω, fs.cPrime * σ < ‖projPrime q z - fs.wPrime σ‖ → F z = 0) := by
    refine ⟨fun z hz => ?_, fun z _ hz => datumF_eq_zero_of_norm_prime_ge fs hσ.σ_pos h hz.le⟩
    have hc'σ : 0 < fs.cPrime * σ := mul_pos fs.cPrime_pos hσ.σ_pos
    have hgt : (3 / 2 : ℝ) * fs.cPrime * σ < ‖projPrime q z - fs.wPrime σ‖ := hz.1.1
    exact ⟨hz.2, by linarith⟩
  -- Step 5 (`c83:aux:W9-F-lem` Step 5): `‖F_σ‖_g ≤ C_F σ^{-2q} δ^{-2}`.
  have step5 : fs.st.S.l2Norm F ≤
      (lamPlus * (2 * constCChi / fs.r1 ^ 2) ^ q *
        ((1 / 3 : ℝ) * Real.sqrt (unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2) +
          (2 * fs.st.S.D) ^ (n - 1) * (1 + fs.st.S.D ^ 2) *
            Real.sqrt ((2 : ℝ) ^ (2 * n - 2) * unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2) *
            (constCChi * (8 * fs.st.Cr / fs.st.cStar) * (8 * fs.st.Cr / (3 * fs.st.cStar))))) *
        σ ^ (-(2 * (q : ℝ))) * (fs.delta σ) ^ (-2 : ℝ) := by
    have h_euclid_sq : fs.st.S.euclidL2NormSq F ≤ M ^ 2 * fs.st.S.scalarEuclidL2NormSq h := by
      unfold Setting.euclidL2NormSq Setting.scalarEuclidL2NormSq
      rw [← MeasureTheory.integral_const_mul (M ^ 2)]
      refine MeasureTheory.integral_mono hF_sq_int (hh_sq_int.const_mul (M ^ 2)) fun z => ?_
      have hsq : ‖F z‖ ^ 2 ≤ (‖h z‖ * M) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (step4 z) 2
      linarith [show (‖h z‖ * M) ^ 2 = M ^ 2 * ‖h z‖ ^ 2 by ring]
    have h_euclid : fs.st.S.euclidL2Norm F ≤ M * fs.st.S.scalarEuclidL2Norm h := by
      unfold Setting.euclidL2Norm Setting.scalarEuclidL2Norm
      calc Real.sqrt (fs.st.S.euclidL2NormSq F)
          ≤ Real.sqrt (M ^ 2 * fs.st.S.scalarEuclidL2NormSq h) := Real.sqrt_le_sqrt h_euclid_sq
        _ = M * Real.sqrt (fs.st.S.scalarEuclidL2NormSq h) := by
            rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM_nonneg]
    have hM_eq : M = (2 * constCChi / fs.r1 ^ 2) ^ q * σ ^ (-(2 * (q : ℝ))) := by
      have hbase : 2 * constCChi / (fs.r1 ^ 2 * σ ^ 2) =
          (2 * constCChi / fs.r1 ^ 2) * (σ ^ 2)⁻¹ := by
        field_simp [fs.r1_pos.ne', hσ.σ_pos.ne']
      rw [show M = (2 * constCChi / (fs.r1 ^ 2 * σ ^ 2)) ^ q from rfl, hbase, mul_pow, inv_pow]
      congr 1
      rw [Real.rpow_neg hσ.σ_pos.le, ← pow_mul,
        show (2 * (q : ℝ)) = ((2 * q : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    calc fs.st.S.l2Norm F
        ≤ lamPlus * fs.st.S.euclidL2Norm F := (hlam_upper F).2 hF_meas
      _ ≤ lamPlus * (M * fs.st.S.scalarEuclidL2Norm h) :=
          mul_le_mul_of_nonneg_left h_euclid hlam_pos.le
      _ ≤ lamPlus * (M * (((1 / 3 : ℝ) *
            Real.sqrt (unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2) +
            (2 * fs.st.S.D) ^ (n - 1) * (1 + fs.st.S.D ^ 2) *
              Real.sqrt ((2 : ℝ) ^ (2 * n - 2) * unitBallVolRd (2 * n - 2) * Real.pi *
                fs.st.S.D ^ 2) *
              (constCChi * (8 * fs.st.Cr / fs.st.cStar) * (8 * fs.st.Cr / (3 * fs.st.cStar)))) *
            (fs.delta σ) ^ (-2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh_norm hM_nonneg) hlam_pos.le
      _ = (lamPlus * (2 * constCChi / fs.r1 ^ 2) ^ q *
            ((1 / 3 : ℝ) * Real.sqrt (unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2) +
              (2 * fs.st.S.D) ^ (n - 1) * (1 + fs.st.S.D ^ 2) *
                Real.sqrt ((2 : ℝ) ^ (2 * n - 2) * unitBallVolRd (2 * n - 2) * Real.pi *
                  fs.st.S.D ^ 2) *
                (constCChi * (8 * fs.st.Cr / fs.st.cStar) * (8 * fs.st.Cr / (3 * fs.st.cStar))))) *
            σ ^ (-(2 * (q : ℝ))) * (fs.delta σ) ^ (-2 : ℝ) := by
          rw [hM_eq]; ring
  exact ⟨step2.1, step2.2.1, step2.2.2, step3.1, step3.2, step5⟩

end Catlin.C83.W9
