import Catlin.Standard.FourierSobolev.KN.RegEll.Defs
import Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaL2

/-!
# Catlin.Standard.FourierSobolev.KN.TanRegEnergyFixedDelta

Fixed-`δ` `L²` bound and subadditivity of the tangential regularized Bessel energy
`RegularizeElliptic.tanRegEnergy` (`lib-p10-kn-tanRegEnergyFixedDelta`).

## Main statement

* `tanRegEnergy_fixedDelta_l2`: at fixed `δ > 0` and `t ≤ 2m`, `tanRegEnergy S sys t δ m χ` is
  bounded by a constant times `S.l2NormSq` on `L²_g`, and its square root is subadditive there.
  The statement is verbatim the private placeholder `tanRegEnergy_fixedDelta_l2` of
  `Catlin/Standard/FourierSobolev/KN/RegEll/Comm/DbarCommutator.lean`.

Proof: `u ↦ (χ u)~_{IJ}` is `L²`-bounded (`memLp_tildeCoeff_of_compact_cutoff`, change of
variables `Ψ` on `tsupport χ ⊆ U_c`), the multiplier `Λ_tan^{t, δ, m}` has symbol bounded by
`max 1 (δ^{-t/2})` and is linear up to null sets on `L²(H₋)` (`memLp_tanBesselL2_halfSpace`,
`tanBesselL2_sub_ae`), and Minkowski in `L²(H₋)` plus the triangle inequality in `ℝ^{FormIdx}`
give subadditivity of `√E`. The helpers come from `KN/TanBesselFixedDeltaL2.lean` through
`open private`.
-/

set_option autoImplicit false

open Catlin MeasureTheory Filter
open scoped ContDiff ENNReal Topology ComplexConjugate

namespace Catlin.Standard.FourierSobolev.KN.TanRegEnergyFixedDelta

open Catlin.Standard.FourierSobolev.KN.TanBesselFixedDelta

open private memLp_tanBesselL2_halfSpace memLp_tildeCoeff_of_compact_cutoff tanBesselL2_sub_ae
  lintegral_enorm_sq_eq_eLpNorm_sq tildeCoeff_smul_sub l2NormSq_smul_le
  from Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaL2

/-- Triangle inequality for the Euclidean norm of a finite family of reals. -/
private lemma sqrt_sum_sq_add_le {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (x i + y i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, x i ^ 2) + Real.sqrt (∑ i ∈ s, y i ^ 2) := by
  have hA : 0 ≤ ∑ i ∈ s, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ ∑ i ∈ s, y i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s x y
  have e : ∑ i ∈ s, (x i + y i) ^ 2 =
      (∑ i ∈ s, x i ^ 2) + 2 * (∑ i ∈ s, x i * y i) + ∑ i ∈ s, y i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hle : ∑ i ∈ s, (x i + y i) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, x i ^ 2) + Real.sqrt (∑ i ∈ s, y i ^ 2)) ^ 2 := by
    rw [e, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
    nlinarith [hcs]
  calc Real.sqrt (∑ i ∈ s, (x i + y i) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ i ∈ s, x i ^ 2) + Real.sqrt (∑ i ∈ s, y i ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = Real.sqrt (∑ i ∈ s, x i ^ 2) + Real.sqrt (∑ i ∈ s, y i ^ 2) :=
        Real.sqrt_sq (by positivity)

/-- Fixed-`δ` `L²` bound and subadditivity of the tangential energy `tanRegEnergy`: at fixed
`δ > 0` and `t ≤ 2m` the symbol of `Λ_tan^{t, δ, m}` is bounded, `Λ_tan^{t, δ, m}` is linear on
`L²(H₋)`, and `u ↦ (χ u)~_{IJ}` is `L²`-bounded (change of variables `Ψ` on the compact set
`tsupport χ ⊆ U_c`), so `√(tanRegEnergy · )` is an `L²`-bounded seminorm. -/
theorem tanRegEnergy_fixedDelta_l2 {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (t : ℝ) (m : ℕ) (ht : t ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ u : PQForm n p q, C83.W9.MemL2Form S u →
        RegularizeElliptic.tanRegEnergy S sys t δ m χ u ≤ C * S.l2NormSq u) ∧
      (∀ u v : PQForm n p q, C83.W9.MemL2Form S u → C83.W9.MemL2Form S v →
        Real.sqrt (RegularizeElliptic.tanRegEnergy S sys t δ m χ (u + v)) ≤
          Real.sqrt (RegularizeElliptic.tanRegEnergy S sys t δ m χ u) +
            Real.sqrt (RegularizeElliptic.tanRegEnergy S sys t δ m χ v)) := by
  classical
  let _ := hU
  set K : Set (Cn n) := tsupport χ with hK
  have hK_comp : IsCompact K := hχ_cs
  have hK_sub : K ⊆ sys.Uc := hχ_sub.trans hU_sub
  have hχc : Continuous χ := hχ_cd.continuous
  obtain ⟨M₀, hM₀⟩ := hχc.bounded_above_of_compact_support hχ_cs
  set M : ℝ := max M₀ 0 with hMdef
  have hM : ∀ z, |χ z| ≤ M := fun z =>
    ((Real.norm_eq_abs (χ z)).symm.trans_le (hM₀ z)).trans (le_max_left _ _)
  obtain ⟨k0, hk0_pos, -, htc⟩ :=
    memLp_tildeCoeff_of_compact_cutoff (p := p) (q := q) S sys hK_comp hK_sub
  set Cδ : ℝ := max (1 : ℝ) (δ ^ (-(t / 2))) with hCδ
  have hv_mem : ∀ u : PQForm n p q, C83.W9.MemL2Form S u →
      C83.W9.MemL2Form S (fun z => (χ z : ℂ) • u z) := fun u hu =>
    W9KohnNirenberg.memL2Form_smul_continuousOn
      ((Complex.continuous_ofReal.comp hχc).continuousOn) hu
  have hv_van : ∀ u : PQForm n p q, ∀ z ∈ S.Ω, z ∉ K → (fun z => (χ z : ℂ) • u z) z = 0 :=
    fun u z _ hzK => by simp [image_eq_zero_of_notMem_tsupport hzK]
  -- The chart coefficients of `χ u` are in `L²(H₋)`; so are their images under `Λ`.
  have hT : ∀ u : PQForm n p q, C83.W9.MemL2Form S u → ∀ a : FormIdx n p q,
      MemLp (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun u hu a =>
    ((htc _ (hv_mem u hu) (hv_van u)).1 a.1 a.2).1
  have hG : ∀ u : PQForm n p q, C83.W9.MemL2Form S u → ∀ a : FormIdx n p q,
      MemLp (TangentialBesselOp.tanBesselL2 t δ m
          (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2)) 2
          (volume.restrict (C83.W9.HalfSpaceOpen n)) ∧
        ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 t δ m
            (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) y‖ₑ ^ 2 ≤
          ENNReal.ofReal (Cδ ^ 2) * ∫⁻ y in C83.W9.HalfSpaceOpen n,
            ‖C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2 y‖ₑ ^ 2 :=
    fun u hu a => memLp_tanBesselL2_halfSpace t m ht hδ (hT u hu a)
  have hAEM : ∀ u : PQForm n p q, C83.W9.MemL2Form S u → ∀ a : FormIdx n p q,
      AEMeasurable (fun y => ‖TangentialBesselOp.tanBesselL2 t δ m
          (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) y‖ₑ ^ 2)
        (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun u hu a =>
    ((hG u hu a).1.aestronglyMeasurable.enorm).pow_const 2
  -- `tanRegEnergy` as a finite sum of squared `L²(H₋)` norms.
  have hE : ∀ u : PQForm n p q, C83.W9.MemL2Form S u →
      RegularizeElliptic.tanRegEnergy S sys t δ m χ u =
        ∑ a : FormIdx n p q, ((eLpNorm (TangentialBesselOp.tanBesselL2 t δ m
          (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2)) 2
          (volume.restrict (C83.W9.HalfSpaceOpen n))).toReal) ^ 2 := by
    intro u hu
    unfold RegularizeElliptic.tanRegEnergy
    rw [lintegral_finsetSum' _ (fun a _ => hAEM u hu a)]
    rw [ENNReal.toReal_sum (fun a _ => by
      rw [lintegral_enorm_sq_eq_eLpNorm_sq (hG u hu a).1.aestronglyMeasurable]
      exact ENNReal.pow_ne_top (hG u hu a).1.eLpNorm_ne_top)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [lintegral_enorm_sq_eq_eLpNorm_sq (hG u hu a).1.aestronglyMeasurable, ENNReal.toReal_pow]
  refine ⟨Cδ ^ 2 * k0⁻¹ * M ^ 2, by positivity, fun u hu => ?_, fun u v hu hv => ?_⟩
  · -- The `L²` bound.
    obtain ⟨-, hsum⟩ := htc _ (hv_mem u hu) (hv_van u)
    have hl2 : S.l2NormSq (fun z => (χ z : ℂ) • u z) ≤ M ^ 2 * S.l2NormSq u :=
      l2NormSq_smul_le hχc hM hu
    have hnn : 0 ≤ S.l2NormSq u := S.l2NormSq_nonneg u
    unfold RegularizeElliptic.tanRegEnergy
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [lintegral_finsetSum' _ (fun a _ => hAEM u hu a)]
    calc ∑ a : FormIdx n p q, ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 t δ m
            (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) y‖ₑ ^ 2
        ≤ ∑ a : FormIdx n p q, ENNReal.ofReal (Cδ ^ 2) * ∫⁻ y in C83.W9.HalfSpaceOpen n,
            ‖C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2 y‖ₑ ^ 2 :=
          Finset.sum_le_sum fun a _ => (hG u hu a).2
      _ = ENNReal.ofReal (Cδ ^ 2) * ∑ a : FormIdx n p q, ∫⁻ y in C83.W9.HalfSpaceOpen n,
            ‖C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2 y‖ₑ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal (Cδ ^ 2) * (ENNReal.ofReal k0⁻¹ *
            ENNReal.ofReal (S.l2NormSq (fun z => (χ z : ℂ) • u z))) := by
          gcongr
      _ ≤ ENNReal.ofReal (Cδ ^ 2) * (ENNReal.ofReal k0⁻¹ *
            ENNReal.ofReal (M ^ 2 * S.l2NormSq u)) := by
          gcongr
      _ = ENNReal.ofReal (Cδ ^ 2 * k0⁻¹ * M ^ 2 * S.l2NormSq u) := by
          rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ k0⁻¹),
            ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Cδ ^ 2)]
          congr 1
          ring
  · -- Subadditivity of `√E`.
    have huv : C83.W9.MemL2Form S (u + v) := W9KohnNirenberg.memL2Form_add hu hv
    set μ : Measure (C87.ChartSpace n) := volume.restrict (C83.W9.HalfSpaceOpen n) with hμ
    -- `Λ (χ (u + v))~ = Λ (χ u)~ + Λ (χ v)~` a.e. on `H₋`.
    have hadd : ∀ a : FormIdx n p q,
        TangentialBesselOp.tanBesselL2 t δ m
            (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • (u + v) z) a.1 a.2) =ᵐ[μ]
          TangentialBesselOp.tanBesselL2 t δ m
              (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) +
            TangentialBesselOp.tanBesselL2 t δ m
              (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • v z) a.1 a.2) := by
      intro a
      have hsplit : C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2 =
          C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • (u + v) z) a.1 a.2 -
            C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • v z) a.1 a.2 := by
        rw [← tildeCoeff_smul_sub sys χ (u + v) v a.1 a.2]
        congr 1
        funext z
        simp
      have hsub := tanBesselL2_sub_ae t m ht hδ (hT (u + v) huv a) (hT v hv a)
      rw [← hsplit] at hsub
      filter_upwards [hsub] with y hy
      simp only [Pi.add_apply, Pi.sub_apply] at hy ⊢
      rw [hy]
      ring
    set x : FormIdx n p q → ℝ := fun a => (eLpNorm (TangentialBesselOp.tanBesselL2 t δ m
      (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2)) 2 μ).toReal with hx
    set y : FormIdx n p q → ℝ := fun a => (eLpNorm (TangentialBesselOp.tanBesselL2 t δ m
      (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • v z) a.1 a.2)) 2 μ).toReal with hy
    set w : FormIdx n p q → ℝ := fun a => (eLpNorm (TangentialBesselOp.tanBesselL2 t δ m
      (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • (u + v) z) a.1 a.2)) 2 μ).toReal with hw
    have hw_le : ∀ a, w a ≤ x a + y a := by
      intro a
      have h1 : eLpNorm (TangentialBesselOp.tanBesselL2 t δ m
            (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • (u + v) z) a.1 a.2)) 2 μ ≤
          eLpNorm (TangentialBesselOp.tanBesselL2 t δ m
              (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2)) 2 μ +
            eLpNorm (TangentialBesselOp.tanBesselL2 t δ m
              (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • v z) a.1 a.2)) 2 μ := by
        rw [eLpNorm_congr_ae (hadd a)]
        exact eLpNorm_add_le (by norm_num)
      have hfin := ENNReal.add_ne_top.mpr ⟨(hG u hu a).1.eLpNorm_ne_top,
        (hG v hv a).1.eLpNorm_ne_top⟩
      have h2 := ENNReal.toReal_mono hfin h1
      rwa [ENNReal.toReal_add (hG u hu a).1.eLpNorm_ne_top (hG v hv a).1.eLpNorm_ne_top] at h2
    have hw_sq : ∑ a : FormIdx n p q, w a ^ 2 ≤ ∑ a : FormIdx n p q, (x a + y a) ^ 2 :=
      Finset.sum_le_sum fun a _ => pow_le_pow_left₀ ENNReal.toReal_nonneg (hw_le a) 2
    rw [hE (u + v) huv, hE u hu, hE v hv]
    exact (Real.sqrt_le_sqrt hw_sq).trans (sqrt_sum_sq_add_le Finset.univ x y)

end Catlin.Standard.FourierSobolev.KN.TanRegEnergyFixedDelta
