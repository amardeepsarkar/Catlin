import Mathlib
import Mathlib.Analysis.Fourier.AddCircle
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Psh
import CConvexGromov.Paper.S18.Lem_18_18_8
import CConvexGromov.Paper.S18.Lem_18_23_12
import CConvexGromov.Paper.S18.Lem_18_23_16
import CConvexGromov.Paper.S18.Lem_18_23_18
import CConvexGromov.Paper.S18.Lem_18_23_20
import CConvexGromov.Standard.Mkh.PartLCircle
import CConvexGromov.Standard.Mkh.PartLGradient
import CConvexGromov.Standard.Mkh.PartLHessian
import CConvexGromov.Standard.Mkh.Taylor2
import Catlin.Core.Domain
import Catlin.Cited.PshHessian
import Catlin.Cited.PshHolomorphicPullback
import Catlin.Cited.WirtingerChainRule

/-!
# Catlin.Standard.Psh.LeviPseudoconvexDomain

Standard-library development for `found:levi-pseudoconvex-domain` (Hörmander, *An Introduction to
Complex Analysis in Several Variables*, 3rd ed., Theorems 2.6.7 and 2.6.12; Krantz, *Function Theory
of Several Complex Variables*, 2nd ed., §3.3).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology InnerProductSpace
open Filter MeasureTheory CConvexGromov CConvexGromov.Standard.Mkh

namespace Catlin.Standard.Psh

section LocalDefining

variable {n : ℕ}

/-- Real-differential characterization of `dFormReal ρ p t = 0`: both `dρ(p) t = 0` and
`dρ(p) (I • t) = 0`. -/
theorem dFormReal_eq_zero_iff (ρ : Cn n → ℝ) (p t : Cn n) :
    dFormReal ρ p t = 0 ↔ fderiv ℝ ρ p t = 0 ∧ fderiv ℝ ρ p (Complex.I • t) = 0 := by
  rw [dFormReal_eq_fderiv]
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im] at hre him
    norm_num at hre him
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

/-- Textbook local defining function condition (with `U` open and `dρ ≠ 0` everywhere on `U`)
is equivalent to `CConvexGromov.IsLocalDefiningFunction 2 Ω p ρ`. -/
theorem isLocalDefiningFunction_iff_open_dr_ne (Ω : Set (Cn n)) (p : Cn n) (ρ : Cn n → ℝ) :
    IsLocalDefiningFunction 2 Ω p ρ ↔
      ∃ U : Set (Cn n), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ 2 ρ U ∧
        (∀ x ∈ U, x ∈ Ω ↔ ρ x < 0) ∧ (∀ x ∈ U, fderiv ℝ ρ x ≠ 0) := by
  constructor
  · rintro ⟨U, hU, hcd, hiff, hne⟩
    obtain ⟨V, hVU, hVopen, hpV⟩ := mem_nhds_iff.mp hU
    have hfc : ContinuousAt (fderiv ℝ ρ) p :=
      ((hcd.mono hVU).continuousOn_fderiv_of_isOpen hVopen (by norm_num)).continuousAt
        (hVopen.mem_nhds hpV)
    have hne_nhds : ∀ᶠ x in 𝓝 p, fderiv ℝ ρ x ≠ 0 :=
      hfc.eventually (isOpen_ne.mem_nhds hne)
    obtain ⟨W, hWV, hWopen, hpW⟩ :=
      mem_nhds_iff.mp (Filter.inter_mem (hVopen.mem_nhds hpV) hne_nhds)
    refine ⟨W, hWopen, hpW, hcd.mono (fun x hx => hVU (hWV hx).1),
      fun x hx => hiff x (hVU (hWV hx).1), fun x hx => (hWV hx).2⟩
  · rintro ⟨U, hUopen, hpU, hcd, hiff, hne⟩
    exact ⟨U, hUopen.mem_nhds hpU, hcd, hiff, hne p hpU⟩

private lemma tendsto_inv_sq_comp_quad_curve {ρ : Cn n → ℝ} {p w ν : Cn n} {a : ℝ}
    (hρ : ContDiffAt ℝ 2 ρ p) (hp0 : ρ p = 0) (hw : fderiv ℝ ρ p w = 0) :
    Tendsto
      (fun t : ℝ => (t ^ 2)⁻¹ * ρ (p + (t • w + (a * t ^ 2) • ν)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (a * fderiv ℝ ρ p ν + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ρ) p w w)) := by
  let B := fderiv ℝ (fderiv ℝ ρ) p
  let γ : ℝ → Cn n := fun t => t • w + (a * t ^ 2) • ν
  have htay := taylor2_peano ρ p hρ
  have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous γ := by fun_prop
    have := hc.tendsto 0
    simp only [γ, zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have ho_t : (fun t : ℝ => ρ (p + γ t) - ρ p - fderiv ℝ ρ p (γ t) -
      (1 / 2 : ℝ) * B (γ t) (γ t)) =o[𝓝[>] (0 : ℝ)] (fun t : ℝ => ‖γ t‖ ^ 2) :=
    htay.comp_tendsto hγ_tend
  have hγ_O : (fun t : ℝ => ‖γ t‖ ^ 2) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(‖w‖ + |a| * ‖ν‖) ^ 2, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hnorm : ‖γ t‖ ≤ t * (‖w‖ + |a| * ‖ν‖) := by
      have ht0 : 0 < t := ht.1
      have ht1 : t ≤ 1 := ht.2.le
      have hle : t * t ≤ t * 1 := mul_le_mul_of_nonneg_left ht1 ht0.le
      have hterm : |a| * (t * t) * ‖ν‖ ≤ |a| * (t * 1) * ‖ν‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (abs_nonneg _)) (norm_nonneg _)
      calc ‖t • w + (a * t ^ 2) • ν‖
          ≤ ‖t • w‖ + ‖(a * t ^ 2) • ν‖ := norm_add_le _ _
        _ = t * ‖w‖ + |a| * (t * t) * ‖ν‖ := by
            simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ht0, sq]
        _ ≤ t * ‖w‖ + |a| * (t * 1) * ‖ν‖ := by linarith
        _ = t * (‖w‖ + |a| * ‖ν‖) := by ring
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖γ t‖ ^ 2 ≤ (t * (‖w‖ + |a| * ‖ν‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (‖w‖ + |a| * ‖ν‖) ^ 2 * t ^ 2 := by ring
  have ho_sq : (fun t : ℝ => ρ (p + γ t) - ρ p - fderiv ℝ ρ p (γ t) -
      (1 / 2 : ℝ) * B (γ t) (γ t)) =o[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ 2) :=
    ho_t.trans_isBigO hγ_O
  have ho_div : Tendsto
      (fun t : ℝ => (t ^ 2)⁻¹ * (ρ (p + γ t) - ρ p - fderiv ℝ ρ p (γ t) -
        (1 / 2 : ℝ) * B (γ t) (γ t)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine ho_sq.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [div_eq_inv_mul]
  have hB_quad : Tendsto
      (fun t : ℝ => (t ^ 2)⁻¹ * ((1 / 2 : ℝ) * B (γ t) (γ t)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * B w w)) := by
    have heq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (t ^ 2)⁻¹ * ((1 / 2 : ℝ) * B (γ t) (γ t)) =
          (1 / 2 : ℝ) * (B w w + (a * t) * B w ν + (a * t) * B ν w + (a ^ 2 * t ^ 2) * B ν ν) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hB_exp : B (γ t) (γ t) =
          t ^ 2 * B w w + (a * t ^ 3) * B w ν + (a * t ^ 3) * B ν w + (a ^ 2 * t ^ 4) * B ν ν := by
        simp only [γ, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
        ring
      rw [hB_exp]
      have ht0 : t ≠ 0 := ht.ne'
      field_simp [ht0]
    have hlim : Tendsto
        (fun t : ℝ => (1 / 2 : ℝ) * (B w w + (a * t) * B w ν + (a * t) * B ν w +
          (a ^ 2 * t ^ 2) * B ν ν))
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * B w w)) := by
      have hc : Continuous (fun t : ℝ => (1 / 2 : ℝ) * (B w w + (a * t) * B w ν + (a * t) * B ν w +
          (a ^ 2 * t ^ 2) * B ν ν)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hlim.congr' (heq.mono fun _ h => h.symm)
  have hlin : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (t ^ 2)⁻¹ * (ρ p + fderiv ℝ ρ p (γ t)) = a * fderiv ℝ ρ p ν := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hfd : fderiv ℝ ρ p (γ t) = (a * t ^ 2) * fderiv ℝ ρ p ν := by
      simp only [γ, map_add, map_smul, smul_eq_mul, hw, mul_zero, zero_add]
    rw [hp0, zero_add, hfd]
    have ht0 : t ≠ 0 := ht.ne'
    field_simp [ht0]
  have hsum := (ho_div.add (tendsto_const_nhds.congr' (hlin.mono fun _ h => h.symm))).add hB_quad
  have hsum' : Tendsto
      (fun t : ℝ => (t ^ 2)⁻¹ * ρ (p + γ t))
      (𝓝[>] (0 : ℝ))
      (𝓝 (0 + a * fderiv ℝ ρ p ν + (1 / 2 : ℝ) * B w w)) := by
    refine hsum.congr' ?_
    filter_upwards with t
    ring
  simpa only [zero_add] using hsum'

/-- **Part (a) of `found:levi-pseudoconvex-domain` (second-order comparison):**
If `Ω` is open, `p ∈ frontier Ω`, and `ρ₁, ρ₂` are `C²` local defining functions of `Ω` at `p`, then
there exists `c > 0` such that `fderiv ℝ ρ₂ p = c • fderiv ℝ ρ₁ p`, `holTangent ρ₂ p = holTangent ρ₁ p`,
and `leviFormVec ρ₂ p v = c * leviFormVec ρ₁ p v` for every `v ∈ holTangent ρ₁ p`. -/
theorem leviFormVec_eq_pos_smul_of_localDefining {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {p : Cn n} (hp : p ∈ frontier Ω) {ρ₁ ρ₂ : Cn n → ℝ}
    (h₁ : IsLocalDefiningFunction 2 Ω p ρ₁) (h₂ : IsLocalDefiningFunction 2 Ω p ρ₂) :
    ∃ c : ℝ, 0 < c ∧
      fderiv ℝ ρ₂ p = c • fderiv ℝ ρ₁ p ∧
      holTangent ρ₂ p = holTangent ρ₁ p ∧
      ∀ v ∈ holTangent ρ₁ p, leviFormVec ρ₂ p v = c * leviFormVec ρ₁ p v := by
  rcases h₁ with ⟨U₁, hU₁, hcd₁, hiff₁, hne₁⟩
  rcases h₂ with ⟨U₂, hU₂, hcd₂, hiff₂, hne₂⟩
  obtain ⟨V, hVU, hVopen, hpV⟩ := mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂)
  have hcd₁V : ContDiffOn ℝ 2 ρ₁ V := hcd₁.mono fun x hx => (hVU hx).1
  have hcd₂V : ContDiffOn ℝ 2 ρ₂ V := hcd₂.mono fun x hx => (hVU hx).2
  have hρ₁_at : ContDiffAt ℝ 2 ρ₁ p := hcd₁V.contDiffAt (hVopen.mem_nhds hpV)
  have hρ₂_at : ContDiffAt ℝ 2 ρ₂ p := hcd₂V.contDiffAt (hVopen.mem_nhds hpV)
  have hd₁ : DifferentiableAt ℝ ρ₁ p := hρ₁_at.differentiableAt (by norm_num)
  have hd₂ : DifferentiableAt ℝ ρ₂ p := hρ₂_at.differentiableAt (by norm_num)
  obtain ⟨hp₁, hp₂, hprop⟩ := Paper.lem_18_23_12 Ω V hΩ hVopen ρ₂ ρ₁ p hpV hp
    (fun x hx => hiff₂ x (hVU hx).2) (fun x hx => hiff₁ x (hVU hx).1) hd₂ hd₁
  obtain ⟨c, hc, hfd_eq⟩ := hprop hne₂ hne₁
  have htan : holTangent ρ₂ p = holTangent ρ₁ p := by
    ext v
    simp only [mem_holTangent, dAt_cplx_eq_dFormReal, dFormReal_eq_zero_iff, hfd_eq,
      smul_apply, smul_eq_mul, mul_eq_zero, hc.ne', false_or]
  have hess_eq : ∀ w : Cn n, fderiv ℝ ρ₁ p w = 0 →
      fderiv ℝ (fderiv ℝ ρ₂) p w w = c * fderiv ℝ (fderiv ℝ ρ₁) p w w := by
    intro w hw
    obtain ⟨u, hu⟩ : ∃ u : Cn n, fderiv ℝ ρ₁ p u ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne₁ (ContinuousLinearMap.ext hall)
    let ν : Cn n := (fderiv ℝ ρ₁ p u)⁻¹ • u
    have hν₁ : fderiv ℝ ρ₁ p ν = 1 := by
      simp [ν, map_smul, smul_eq_mul, inv_mul_cancel₀ hu]
    have hν₂ : fderiv ℝ ρ₂ p ν = c := by
      rw [hfd_eq, smul_apply, smul_eq_mul, hν₁, mul_one]
    have hle : ∀ a : ℝ, a < -(1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ρ₁) p w w →
        a * c + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ρ₂) p w w ≤ 0 := by
      intro a ha
      let γ : ℝ → Cn n := fun t => t • w + (a * t ^ 2) • ν
      have hlim₁ := tendsto_inv_sq_comp_quad_curve (a := a) (ν := ν) hρ₁_at hp₂ hw
      have hlim₂ := tendsto_inv_sq_comp_quad_curve (a := a) (ν := ν) hρ₂_at hp₁
        (by rw [hfd_eq, smul_apply, smul_eq_mul, hw, mul_zero])
      rw [hν₁, mul_one] at hlim₁
      rw [hν₂] at hlim₂
      have hlt1 : a + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ρ₁) p w w < 0 := by linarith
      have hev₁ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (t ^ 2)⁻¹ * ρ₁ (p + γ t) < 0 :=
        hlim₁.eventually (Iio_mem_nhds hlt1)
      have hevV : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), p + γ t ∈ V := by
        have hc_γ : Continuous (fun t : ℝ => p + γ t) := by fun_prop
        have h0V : (fun t : ℝ => p + γ t) 0 ∈ V := by simpa [γ] using hpV
        exact (hc_γ.tendsto 0 |>.mono_left nhdsWithin_le_nhds).eventually (hVopen.mem_nhds h0V)
      have hev₂ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (t ^ 2)⁻¹ * ρ₂ (p + γ t) ≤ 0 := by
        filter_upwards [hev₁, hevV, self_mem_nhdsWithin] with t ht₁ htV (htpos : 0 < t)
        have hρ₁_neg : ρ₁ (p + γ t) < 0 := by
          have ht2 : 0 < (t ^ 2)⁻¹ := by positivity
          exact neg_of_mul_neg_right ht₁ ht2.le
        have hmemΩ : p + γ t ∈ Ω := (hiff₁ (p + γ t) (hVU htV).1).mpr hρ₁_neg
        have hρ₂_neg : ρ₂ (p + γ t) < 0 := (hiff₂ (p + γ t) (hVU htV).2).mp hmemΩ
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hρ₂_neg.le
      exact le_of_tendsto hlim₂ hev₂
    have hge : ∀ a : ℝ, -(1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ρ₁) p w w < a →
        0 ≤ a * c + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ρ₂) p w w := by
      intro a ha
      let γ : ℝ → Cn n := fun t => t • w + (a * t ^ 2) • ν
      have hlim₁ := tendsto_inv_sq_comp_quad_curve (a := a) (ν := ν) hρ₁_at hp₂ hw
      have hlim₂ := tendsto_inv_sq_comp_quad_curve (a := a) (ν := ν) hρ₂_at hp₁
        (by rw [hfd_eq, smul_apply, smul_eq_mul, hw, mul_zero])
      rw [hν₁, mul_one] at hlim₁
      rw [hν₂] at hlim₂
      have hgt1 : 0 < a + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ρ₁) p w w := by linarith
      have hev₁ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < (t ^ 2)⁻¹ * ρ₁ (p + γ t) :=
        hlim₁.eventually (Ioi_mem_nhds hgt1)
      have hevV : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), p + γ t ∈ V := by
        have hc_γ : Continuous (fun t : ℝ => p + γ t) := by fun_prop
        have h0V : (fun t : ℝ => p + γ t) 0 ∈ V := by simpa [γ] using hpV
        exact (hc_γ.tendsto 0 |>.mono_left nhdsWithin_le_nhds).eventually (hVopen.mem_nhds h0V)
      have hev₂ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ (t ^ 2)⁻¹ * ρ₂ (p + γ t) := by
        filter_upwards [hev₁, hevV, self_mem_nhdsWithin] with t ht₁ htV (htpos : 0 < t)
        have hρ₁_pos : 0 < ρ₁ (p + γ t) := by
          have ht2 : 0 < (t ^ 2)⁻¹ := by positivity
          exact pos_of_mul_pos_right ht₁ ht2.le
        have hnotΩ : p + γ t ∉ Ω := fun hmem =>
          hρ₁_pos.not_gt ((hiff₁ (p + γ t) (hVU htV).1).mp hmem)
        have hρ₂_nneg : 0 ≤ ρ₂ (p + γ t) := not_lt.mp fun hlt =>
          hnotΩ ((hiff₂ (p + γ t) (hVU htV).2).mpr hlt)
        exact mul_nonneg (by positivity) hρ₂_nneg
      exact ge_of_tendsto hlim₂ hev₂
    have h1 : (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ρ₂) p w w ≤
        (1 / 2 : ℝ) * (c * fderiv ℝ (fderiv ℝ ρ₁) p w w) := by
      by_contra hlt
      push Not at hlt
      set δ := (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ρ₂) p w w -
        (1 / 2 : ℝ) * (c * fderiv ℝ (fderiv ℝ ρ₁) p w w)
      have hδ : 0 < δ := sub_pos.mpr hlt
      have hbound := hle (-(1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ρ₁) p w w - δ / (2 * c))
        (sub_lt_self _ (by positivity))
      have hexp : (-(1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ρ₁) p w w - δ / (2 * c)) * c +
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ρ₂) p w w = δ / 2 := by
        dsimp [δ]
        field_simp [hc.ne']
        ring
      linarith
    have h2 : (1 / 2 : ℝ) * (c * fderiv ℝ (fderiv ℝ ρ₁) p w w) ≤
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ρ₂) p w w := by
      by_contra hlt
      push Not at hlt
      set δ := (1 / 2 : ℝ) * (c * fderiv ℝ (fderiv ℝ ρ₁) p w w) -
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ρ₂) p w w
      have hδ : 0 < δ := sub_pos.mpr hlt
      have hbound := hge (-(1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ρ₁) p w w + δ / (2 * c))
        (lt_add_of_pos_right _ (by positivity))
      have hexp : (-(1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ρ₁) p w w + δ / (2 * c)) * c +
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ρ₂) p w w = -δ / 2 := by
        dsimp [δ]
        field_simp [hc.ne']
        ring
      linarith
    linarith
  refine ⟨c, hc, hfd_eq, htan, fun v hv => ?_⟩
  rw [mem_holTangent, dAt_cplx_eq_dFormReal, dFormReal_eq_zero_iff] at hv
  rw [leviFormVec_eq_hessian ρ₂ p hρ₂_at v, leviFormVec_eq_hessian ρ₁ p hρ₁_at v,
    hess_eq v hv.1, hess_eq (Complex.I • v) hv.2]
  ring

/-- **Part (a) of `found:levi-pseudoconvex-domain`:** Levi condition independence of the `C²` local
defining function at `p ∈ frontier Ω`. -/
theorem leviPscAt_of_localDefining {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {p : Cn n} (hp : p ∈ frontier Ω) {ρ₁ ρ₂ : Cn n → ℝ}
    (h₁ : IsLocalDefiningFunction 2 Ω p ρ₁) (h₂ : IsLocalDefiningFunction 2 Ω p ρ₂)
    (hlevi : LeviPscAt ρ₁ p) : LeviPscAt ρ₂ p := by
  obtain ⟨c, hc, _, htan, hform⟩ := leviFormVec_eq_pos_smul_of_localDefining hΩ hp h₁ h₂
  rw [leviPscAt_iff_leviFormVec] at hlevi ⊢
  intro ξ hξ
  have hξ_hol : ξ ∈ holTangent ρ₂ p := by simpa [mem_holTangent, dAt_cplx_eq_dFormReal] using hξ
  rw [htan] at hξ_hol
  have hξ₁ : dFormReal ρ₁ p ξ = 0 := by simpa [mem_holTangent, dAt_cplx_eq_dFormReal] using hξ_hol
  rw [hform ξ hξ_hol]
  exact mul_nonneg hc.le (hlevi ξ hξ₁)

end LocalDefining

section ExhaustionToLevi

variable {n : ℕ}

private lemma hasFDerivAt_realShift (p : Cn n) (δ : ℝ) (w : Cn n) :
    HasFDerivAt (fun y : Cn n => p + δ • y) (δ • ContinuousLinearMap.id ℝ (Cn n)) w :=
  ((hasFDerivAt_id w).const_smul δ).const_add p

private lemma contDiff_realShift (p : Cn n) (δ : ℝ) :
    ContDiff ℝ 2 (fun y : Cn n => p + δ • y) :=
  contDiff_const.add ((contDiff_const (c := δ)).smul contDiff_id)

private lemma rhoTilde_contDiff {V : Set (Cn n)} (hVopen : IsOpen V) {p : Cn n} {δ : ℝ}
    (hδ_pos : 0 < δ) (hball2 : Metric.ball p (2 * δ) ⊆ V) {ρ : Cn n → ℝ}
    (hcd : ContDiffOn ℝ 2 ρ V) (φ : ContDiffBump (0 : Cn n)) (hφ_out : φ.rOut = 3 / 2) :
    ContDiff ℝ 2 (fun w : Cn n => φ w * if ‖w‖ < 2 then ρ (p + δ • w) else 0) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : ‖w‖ < 7 / 4
  · have hmem : p + δ • w ∈ Metric.ball p (2 * δ) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ_pos.le]
      nlinarith
    have hcd_w : ContDiffAt ℝ 2 (fun y : Cn n => φ y * ρ (p + δ • y)) w :=
      φ.contDiffAt.mul
        ((hcd.contDiffAt (hVopen.mem_nhds (hball2 hmem))).comp w (contDiff_realShift p δ).contDiffAt)
    refine hcd_w.congr_of_eventuallyEq ?_
    have hball_mem : w ∈ Metric.ball (0 : Cn n) (7 / 4) := by
      simpa [Metric.mem_ball, dist_zero_right] using hw
    filter_upwards [Metric.isOpen_ball.mem_nhds hball_mem] with y hy
    have hy2 : ‖y‖ < 2 := by
      have : ‖y‖ < 7 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hy
      linarith
    simp only [hy2, ↓reduceIte]
  · push Not at hw
    have hopen : IsOpen {y : Cn n | 3 / 2 < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hw_mem : w ∈ {y : Cn n | 3 / 2 < ‖y‖} := by show (3 / 2 : ℝ) < ‖w‖; linarith
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hw_mem] with y (hy : 3 / 2 < ‖y‖)
    have hφ0 : φ y = 0 := φ.zero_of_le_dist (by rw [dist_zero_right, hφ_out]; exact hy.le)
    rw [hφ0, zero_mul]

/-- **Direction `(→)` of `found:levi-pseudoconvex-domain` (b) (for `C²` local defining functions):**
`IsOpen Ω → IsPseudoconvex Ω → IsLeviPseudoconvex Ω`. -/
theorem isLeviPseudoconvex_of_isPseudoconvex {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (hpc : IsPseudoconvex Ω) : IsLeviPseudoconvex Ω := by
  intro p hp ρ hρ
  rw [leviPscAt_iff_leviFormVec]
  by_contra hnot
  push Not at hnot
  obtain ⟨t, ht, hneg⟩ := hnot
  rcases hρ with ⟨U, hU, hcd, hiff, hne⟩
  obtain ⟨V, hVU, hVopen, hpV⟩ := mem_nhds_iff.mp hU
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hVopen p hpV
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hball2 : Metric.ball p (2 * δ) ⊆ V := by
    intro x hx
    apply hball
    rw [Metric.mem_ball] at hx ⊢
    dsimp [δ] at hx
    linarith
  let φ : ContDiffBump (0 : Cn n) := ⟨1, 3 / 2, by norm_num, by norm_num⟩
  let ρtilde : Cn n → ℝ := fun w => φ w * if ‖w‖ < 2 then ρ (p + δ • w) else 0
  have hρtilde_c2 : ContDiff ℝ 2 ρtilde :=
    rhoTilde_contDiff hVopen hδ_pos hball2 (hcd.mono hVU) φ rfl
  have hρtilde_eq_closedBall : ∀ w : Cn n, ‖w‖ ≤ 1 → ρtilde w = ρ (p + δ • w) := by
    intro w hw
    have hw2 : ‖w‖ < 2 := by linarith
    have hw_mem : w ∈ Metric.closedBall (0 : Cn n) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw
    simp [ρtilde, hw2, φ.one_of_mem_closedBall hw_mem]
  have hev_eq : ρtilde =ᶠ[𝓝 (0 : Cn n)] fun w => ρ (p + δ • w) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with w hw
    have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    exact hρtilde_eq_closedBall w hw1.le
  have hρ_at : ContDiffAt ℝ 2 ρ p := (hcd.mono hVU).contDiffAt (hVopen.mem_nhds hpV)
  have hρtilde0 : ρtilde 0 = 0 := by
    rw [hρtilde_eq_closedBall 0 (by simp)]
    simp only [smul_zero, add_zero]
    exact IsLocalDefiningFunction.apply_eq_zero ⟨U, hU, hcd, hiff, hne⟩ hp
  have hfd_tilde : fderiv ℝ ρtilde 0 = δ • fderiv ℝ ρ p := by
    rw [hev_eq.fderiv_eq]
    have hρp : HasFDerivAt ρ (fderiv ℝ ρ p) (p + δ • (0 : Cn n)) := by
      simpa using (hρ_at.differentiableAt (by norm_num)).hasFDerivAt
    have hcomp := hρp.comp 0 (hasFDerivAt_realShift p δ 0)
    change fderiv ℝ (fun y => ρ (p + δ • y)) 0 = δ • fderiv ℝ ρ p
    simpa [Function.comp_def, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] using hcomp.fderiv
  have hne_tilde : fderiv ℝ ρtilde 0 ≠ 0 := by
    rw [hfd_tilde]
    exact smul_ne_zero hδ_pos.ne' hne
  have ht_tilde : dFormReal ρtilde 0 t = 0 := by
    rw [dFormReal_eq_zero_iff, hfd_tilde]
    have h0 := (dFormReal_eq_zero_iff ρ p t).mp ht
    simp [h0.1, h0.2]
  have hB_tilde : ∀ u v : Cn n,
      fderiv ℝ (fderiv ℝ ρtilde) 0 u v = δ ^ 2 * fderiv ℝ (fderiv ℝ ρ) p u v := by
    have h1 : fderiv ℝ ρtilde =ᶠ[𝓝 (0 : Cn n)] fun w => δ • fderiv ℝ ρ (p + δ • w) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with w hw
      have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hev_w : ρtilde =ᶠ[𝓝 w] fun y => ρ (p + δ • y) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with y hy
        have hy1 : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
        exact hρtilde_eq_closedBall y hy1.le
      rw [hev_w.fderiv_eq]
      have hmem_ball : p + δ • w ∈ Metric.ball p (2 * δ) := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hδ_pos.le]
        nlinarith
      have hρdw : DifferentiableAt ℝ ρ (p + δ • w) :=
        ((hcd.mono hVU).contDiffAt (hVopen.mem_nhds (hball2 hmem_ball))).differentiableAt
          (by norm_num)
      have hcomp := (hρdw.hasFDerivAt.comp w (hasFDerivAt_realShift p δ w)).fderiv
      change fderiv ℝ (fun y => ρ (p + δ • y)) w = _
      simpa [Function.comp_def, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] using hcomp
    have hd2_ρ : HasFDerivAt (fderiv ℝ ρ) (fderiv ℝ (fderiv ℝ ρ) p) (p + δ • (0 : Cn n)) := by
      simpa using ((hρ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    have hcomp2 : HasFDerivAt (fun w : Cn n => δ • fderiv ℝ ρ (p + δ • w))
        (δ • ((fderiv ℝ (fderiv ℝ ρ) p).comp (δ • ContinuousLinearMap.id ℝ (Cn n)))) 0 :=
      (hd2_ρ.comp 0 (hasFDerivAt_realShift p δ 0)).const_smul δ
    intro u v
    rw [h1.fderiv_eq, hcomp2.fderiv]
    simp [sq, mul_assoc]
  have hneg_tilde : leviFormVec ρtilde 0 t < 0 := by
    have hL := leviFormVec_eq_hessian ρ p hρ_at t
    rw [leviFormVec_eq_hessian ρtilde 0 hρtilde_c2.contDiffAt t,
      hB_tilde t t, hB_tilde (Complex.I • t) (Complex.I • t)]
    have hfac : (1 / 4 : ℝ) * (δ ^ 2 * fderiv ℝ (fderiv ℝ ρ) p t t +
        δ ^ 2 * fderiv ℝ (fderiv ℝ ρ) p (Complex.I • t) (Complex.I • t)) =
        δ ^ 2 * leviFormVec ρ p t := by
      rw [hL]; ring
    rw [hfac]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hδ_pos) hneg
  obtain ⟨ν, T, M, s₀, κ, hs₀, hκ, hdisc⟩ :=
    Paper.lem_18_23_20 ρtilde hρtilde_c2 0 hρtilde0 hne_tilde t ht_tilde hneg_tilde
  rcases hpc with ⟨_, ψ, hψ, hcomp⟩
  let K : Set (Cn n) := Metric.closedBall p δ ∩ ρ ⁻¹' Set.Iic (-κ)
  have hball_sub_V : Metric.closedBall p δ ⊆ V := by
    intro x hx
    apply hball2
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hx
    linarith
  have hρ_cont_ball : ContinuousOn ρ (Metric.closedBall p δ) :=
    (hcd.continuousOn.mono hVU).mono hball_sub_V
  have hK_closed : IsClosed K :=
    hρ_cont_ball.preimage_isClosed_of_isClosed (isCompact_closedBall p δ).isClosed isClosed_Iic
  have hKc : IsCompact K :=
    (isCompact_closedBall p δ).of_isClosed_subset hK_closed Set.inter_subset_left
  have hKΩ : K ⊆ Ω := fun x hx =>
    (hiff x (hVU (hball_sub_V hx.1))).mpr (lt_of_le_of_lt hx.2 (by linarith))
  obtain ⟨m, hm⟩ := hKc.exists_bound_of_continuousOn (hψ.1.mono hKΩ)
  have hmem : ∀ s : ℝ, 0 < s → s ≤ s₀ → p - (s * δ) • ν ∈ {z | z ∈ Ω ∧ ψ z ≤ m} := by
    intro s hs hs'
    let P' : Cn n := p - (s * δ) • ν
    let T' : Cn n := (δ : ℂ) • T
    let M' : Cn n := (δ : ℂ) • M
    have hpt_eq : ∀ ζ : ℂ, P' + ζ • T' + ζ ^ 2 • M' =
        p + δ • (0 - s • ν + ζ • T + ζ ^ 2 • M) := by
      intro ζ
      ext i
      simp [P', T', M']
      ring
    have hin : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → P' + ζ • T' + ζ ^ 2 • M' ∈ Ω := by
      intro ζ hζ
      have hd := hdisc s hs hs' ζ hζ
      have hw_norm : ‖0 - s • ν + ζ • T + ζ ^ 2 • M‖ ≤ 1 := by
        simpa [dist_zero_right] using hd.1
      have hw_mem : p + δ • (0 - s • ν + ζ • T + ζ ^ 2 • M) ∈ Metric.closedBall p δ := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hδ_pos.le]
        exact mul_le_of_le_one_right hδ_pos.le hw_norm
      rw [hpt_eq ζ]
      apply (hiff _ (hVU (hball_sub_V hw_mem))).mpr
      rw [← hρtilde_eq_closedBall _ hw_norm]
      exact hd.2.1
    obtain ⟨ζ, hζ, hle⟩ := Paper.lem_18_23_18 Ω hΩ ψ hψ P' T' M' hin
    have hd := hdisc s hs hs' ζ hζ.le
    have hw_norm : ‖0 - s • ν + ζ • T + ζ ^ 2 • M‖ ≤ 1 := by
      simpa [dist_zero_right] using hd.1
    have hw_mem : P' + ζ • T' + ζ ^ 2 • M' ∈ K := by
      rw [hpt_eq ζ]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hδ_pos.le]
        exact mul_le_of_le_one_right hδ_pos.le hw_norm
      · show ρ (p + δ • (0 - s • ν + ζ • T + ζ ^ 2 • M)) ≤ -κ
        rw [← hρtilde_eq_closedBall _ hw_norm]
        exact hd.2.2 hζ
    refine ⟨?_, hle.trans ((le_abs_self _).trans (hm _ hw_mem))⟩
    simpa using hin 0 (by simp)
  have hclosed : IsClosed {z | z ∈ Ω ∧ ψ z ≤ m} := (hcomp m).isClosed
  have htend : Tendsto (fun s : ℝ => p - (s * δ) • ν) (𝓝[>] 0) (𝓝 p) := by
    have hc : Continuous (fun s : ℝ => p - (s * δ) • ν) := by fun_prop
    have h0 := hc.tendsto 0
    simp only [zero_mul, zero_smul, sub_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), p - (s * δ) • ν ∈ {z | z ∈ Ω ∧ ψ z ≤ m} := by
    filter_upwards [Ioc_mem_nhdsGT hs₀] with s hs using hmem s hs.1 hs.2
  have hpΩ : p ∈ Ω := (hclosed.mem_of_tendsto htend hev).1
  rw [hΩ.frontier_eq] at hp
  exact hp.2 hpΩ

end ExhaustionToLevi

section LeviToExhaustion

variable {n : ℕ}

private lemma real_inner_I_smul_I_smul (a b : Cn n) :
    inner ℝ (Complex.I • a) (Complex.I • b) = inner ℝ a b := by
  have hsq : ∀ z : Cn n, ‖Complex.I • z‖ ^ 2 = ‖z‖ ^ 2 := fun z => by rw [norm_I_smul]
  have h1 := norm_add_sq_real (Complex.I • a) (Complex.I • b)
  have h2 := norm_add_sq_real a b
  rw [← smul_add, hsq (a + b), hsq a, hsq b] at h1
  linarith

private lemma real_inner_I_smul_right (a b : Cn n) :
    inner ℝ a (Complex.I • b) = -inner ℝ (Complex.I • a) b := by
  have h := real_inner_I_smul_I_smul a (Complex.I • b)
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, inner_neg_right] at h
  linarith

private lemma contDiff_max_zero_sq : ContDiff ℝ 1 (fun s : ℝ => (max s 0) ^ 2) := by
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv (𝕜 := ℝ)]
  have hder : ∀ s : ℝ, HasDerivAt (fun x : ℝ => (max x 0) ^ 2) (2 * max s 0) s := by
    intro s
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s := hasDerivAt_const s 0
      have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 s] fun y : ℝ => (max y 0) ^ 2 := by
        filter_upwards [Iio_mem_nhds hs] with y (hy : y < 0)
        simp [max_eq_right hy.le]
      simpa [max_eq_right hs.le] using h0.congr_of_eventuallyEq hev.symm
    · rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have ho : (fun h : ℝ => (max (0 + h) 0) ^ 2 - (max (0 : ℝ) 0) ^ 2 - h • (0 : ℝ)) =o[𝓝 0]
          fun h : ℝ => h := by
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
        have hlt : |h| < c := by simpa [Real.dist_eq] using hh
        rw [zero_add, max_self, zero_pow (by decide), sub_zero, smul_eq_mul, mul_zero, sub_zero,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
        by_cases h0 : 0 ≤ h
        · have hle : h ≤ c := le_trans (le_abs_self h) hlt.le
          rw [max_eq_left h0, abs_of_nonneg h0, sq]
          exact mul_le_mul_of_nonneg_right hle h0
        · rw [max_eq_right (le_of_not_ge h0), abs_zero, zero_pow (by decide)]
          exact mul_nonneg hc.le (abs_nonneg _)
      simpa using ho
    · have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * s) s := by
        simpa using (hasDerivAt_pow 2 s)
      have hev : (fun y : ℝ => y ^ 2) =ᶠ[𝓝 s] fun y : ℝ => (max y 0) ^ 2 := by
        filter_upwards [Ioi_mem_nhds hs] with y (hy : 0 < y)
        simp [max_eq_left hy.le]
      simpa [max_eq_left hs.le] using hsq.congr_of_eventuallyEq hev.symm
  refine ⟨fun s => (hder s).differentiableAt, by simp, ?_⟩
  have hderiv : deriv (fun s : ℝ => (max s 0) ^ 2) = fun s : ℝ => 2 * max s 0 :=
    funext fun s => (hder s).deriv
  rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero, hderiv]
  fun_prop

private lemma contDiff_max_zero_cube : ContDiff ℝ 2 (fun s : ℝ => (max s 0) ^ 3) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv (𝕜 := ℝ)]
  have hder : ∀ s : ℝ, HasDerivAt (fun x : ℝ => (max x 0) ^ 3) (3 * (max s 0) ^ 2) s := by
    intro s
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s := hasDerivAt_const s 0
      have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 s] fun y : ℝ => (max y 0) ^ 3 := by
        filter_upwards [Iio_mem_nhds hs] with y (hy : y < 0)
        simp [max_eq_right hy.le]
      simpa [max_eq_right hs.le] using h0.congr_of_eventuallyEq hev.symm
    · rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have ho : (fun h : ℝ => (max (0 + h) 0) ^ 3 - (max (0 : ℝ) 0) ^ 3 - h • (0 : ℝ)) =o[𝓝 0]
          fun h : ℝ => h := by
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos hc)] with h hh
        have hlt : |h| < min 1 c := by simpa [Real.dist_eq] using hh
        have h1 : |h| ≤ 1 := (lt_of_lt_of_le hlt (min_le_left _ _)).le
        have hc' : |h| ≤ c := (lt_of_lt_of_le hlt (min_le_right _ _)).le
        rw [zero_add, max_self, zero_pow (by decide), sub_zero, smul_eq_mul, mul_zero, sub_zero,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
        by_cases h0 : 0 ≤ h
        · have h1' : h ≤ 1 := le_trans (le_abs_self h) h1
          have hc'' : h ≤ c := le_trans (le_abs_self h) hc'
          rw [max_eq_left h0, abs_of_nonneg h0, pow_succ]
          calc h ^ 2 * h = h * (h * h) := by ring
            _ ≤ c * (1 * h) := mul_le_mul hc'' (mul_le_mul h1' le_rfl h0 zero_le_one) (by positivity) hc.le
            _ = c * h := by ring
        · rw [max_eq_right (le_of_not_ge h0), abs_zero, zero_pow (by decide)]
          exact mul_nonneg hc.le (abs_nonneg _)
      simpa using ho
    · have hcb : HasDerivAt (fun y : ℝ => y ^ 3) (3 * s ^ 2) s := by
        simpa using (hasDerivAt_pow 3 s)
      have hev : (fun y : ℝ => y ^ 3) =ᶠ[𝓝 s] fun y : ℝ => (max y 0) ^ 3 := by
        filter_upwards [Ioi_mem_nhds hs] with y (hy : 0 < y)
        simp [max_eq_left hy.le]
      simpa [max_eq_left hs.le] using hcb.congr_of_eventuallyEq hev.symm
  refine ⟨fun s => (hder s).differentiableAt, by simp, ?_⟩
  have heq : deriv (fun s : ℝ => (max s 0) ^ 3) = fun s : ℝ => 3 * (max s 0) ^ 2 :=
    funext fun s => (hder s).deriv
  rw [heq]
  exact contDiff_const.mul contDiff_max_zero_sq

private lemma deriv_max_zero_cube (s : ℝ) :
    deriv (fun x : ℝ => (max x 0) ^ 3) s = 3 * (max s 0) ^ 2 := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s := hasDerivAt_const s 0
    have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 s] fun y : ℝ => (max y 0) ^ 3 := by
      filter_upwards [Iio_mem_nhds hs] with y (hy : y < 0)
      simp [max_eq_right hy.le]
    simpa [max_eq_right hs.le] using (h0.congr_of_eventuallyEq hev.symm).deriv
  · have hc := ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1)).mp
      contDiff_max_zero_cube).2.2.continuous.tendsto 0
    have hlim : Tendsto (fun t : ℝ => deriv (fun x : ℝ => (max x 0) ^ 3) t)
        (𝓝[<] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      have h0' : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
      have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 t] fun y : ℝ => (max y 0) ^ 3 := by
        filter_upwards [Iio_mem_nhds ht] with y (hy : y < 0)
        simp [max_eq_right hy.le]
      exact (h0'.congr_of_eventuallyEq hev.symm).deriv.symm
    simpa using tendsto_nhds_unique (hc.mono_left nhdsWithin_le_nhds) hlim
  · have hcb : HasDerivAt (fun y : ℝ => y ^ 3) (3 * s ^ 2) s := by
      simpa using (hasDerivAt_pow 3 s)
    have hev : (fun y : ℝ => y ^ 3) =ᶠ[𝓝 s] fun y : ℝ => (max y 0) ^ 3 := by
      filter_upwards [Ioi_mem_nhds hs] with y (hy : 0 < y)
      simp [max_eq_left hy.le]
    simpa [max_eq_left hs.le] using (hcb.congr_of_eventuallyEq hev.symm).deriv

private lemma deriv2_max_zero_cube (s : ℝ) :
    deriv (deriv (fun x : ℝ => (max x 0) ^ 3)) s = 6 * max s 0 := by
  have heq : deriv (fun x : ℝ => (max x 0) ^ 3) = fun x : ℝ => 3 * (max x 0) ^ 2 :=
    funext deriv_max_zero_cube
  rw [heq]
  have hsq : deriv (fun x : ℝ => (max x 0) ^ 2) = fun x : ℝ => 2 * max x 0 := by
    funext x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
      have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 x] fun y : ℝ => (max y 0) ^ 2 := by
        filter_upwards [Iio_mem_nhds hx] with y (hy : y < 0)
        simp [max_eq_right hy.le]
      simpa [max_eq_right hx.le] using (h0.congr_of_eventuallyEq hev.symm).deriv
    · have hc := ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 0)).mp
        contDiff_max_zero_sq).2.2.continuous.tendsto 0
      have hlim : Tendsto (fun t : ℝ => deriv (fun y : ℝ => (max y 0) ^ 2) t)
          (𝓝[<] (0 : ℝ)) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
        have h0' : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
        have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 t] fun y : ℝ => (max y 0) ^ 2 := by
          filter_upwards [Iio_mem_nhds ht] with y (hy : y < 0)
          simp [max_eq_right hy.le]
        exact (h0'.congr_of_eventuallyEq hev.symm).deriv.symm
      simpa using tendsto_nhds_unique (hc.mono_left nhdsWithin_le_nhds) hlim
    · have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      have hev : (fun y : ℝ => y ^ 2) =ᶠ[𝓝 x] fun y : ℝ => (max y 0) ^ 2 := by
        filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
        simp [max_eq_left hy.le]
      simpa [max_eq_left hx.le] using (h2.congr_of_eventuallyEq hev.symm).deriv
  have hdiff : DifferentiableAt ℝ (fun x : ℝ => (max x 0) ^ 2) s :=
    contDiff_max_zero_sq.differentiable (by norm_num) s
  rw [deriv_const_mul _ hdiff, hsq]
  ring

private lemma rgrad_signedDist_weingarten {Ω : Set (Cn n)}
    {r₀ : ℝ} (hr₀ : 0 < r₀) {ν : Cn n → Cn n}
    (hν : ∀ p ∈ frontier Ω, ‖ν p‖ = 1 ∧ ∀ t : ℝ, |t| < r₀ →
      signedDist Ω (p + t • ν p) = t ∧
      ContDiffAt ℝ 2 (signedDist Ω) (p + t • ν p) ∧
      fderiv ℝ (signedDist Ω) (p + t • ν p) = innerSL ℝ (ν p))
    (hfoot : ∀ x : Cn n, ∃ p ∈ frontier Ω, x = p + signedDist Ω x • ν p)
    (hcd_tube : ContDiffOn ℝ 2 (signedDist Ω) (tubularNbhd Ω r₀))
    (hopen_tube : IsOpen (tubularNbhd Ω r₀))
    {x : Cn n} (hx : x ∈ tubularNbhd Ω r₀) :
    let ρ := signedDist Ω
    let G := rgrad ρ
    let p := x - ρ x • G x
    p ∈ frontier Ω ∧ p ∈ tubularNbhd Ω r₀ ∧ G x = ν p ∧
      fderiv ℝ G p (G x) = 0 ∧
      ∀ w : Cn n,
        fderiv ℝ G x w - (-ρ x) • fderiv ℝ G p (fderiv ℝ G x w) = fderiv ℝ G p w := by
  let ρ := signedDist Ω
  let G := rgrad ρ
  have hrgrad_eq : ∀ y ∈ tubularNbhd Ω r₀, ∃ q ∈ frontier Ω,
      y = q + ρ y • ν q ∧ G y = ν q := by
    intro y hy
    obtain ⟨q, hq, hyq⟩ := hfoot y
    have hfd := ((hν q hq).2 (ρ y) hy.2).2.2
    rw [← hyq] at hfd
    have hGq : G y = ν q := by
      apply ext_inner_right ℝ
      intro w
      rw [← fderiv_eq_inner_rgrad, hfd, innerSL_apply_apply]
    exact ⟨q, hq, hyq, hGq⟩
  obtain ⟨p₀, hp₀, hxp₀, hGx⟩ := hrgrad_eq x hx
  have hp_eq : x - ρ x • G x = p₀ := by
    calc x - ρ x • G x = (p₀ + ρ x • ν p₀) - ρ x • ν p₀ := by rw [hGx]; nth_rw 1 [hxp₀]
      _ = p₀ := by abel
  have hp_tube : p₀ ∈ tubularNbhd Ω r₀ := by
    refine ⟨hx.1, ?_⟩
    have h0 := ((hν p₀ hp₀).2 0 (by simpa using hr₀)).1
    simp only [zero_smul, add_zero] at h0
    change |signedDist Ω p₀| < r₀
    rw [h0, abs_zero]
    exact hr₀
  have hG_const_line : ∀ s : ℝ, |s| < r₀ → G (p₀ + s • ν p₀) = ν p₀ := by
    intro s hs
    have hfd := ((hν p₀ hp₀).2 s hs).2.2
    apply ext_inner_right ℝ
    intro w
    rw [← fderiv_eq_inner_rgrad, hfd, innerSL_apply_apply]
  have hG_cd : ContDiffOn ℝ 1 G (tubularNbhd Ω r₀) := by
    have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ ρ) (tubularNbhd Ω r₀) :=
      hcd_tube.fderiv_of_isOpen hopen_tube (by norm_num)
    exact ((InnerProductSpace.toDual ℝ (Cn n)).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp_contDiffOn
      hfd_cd
  have hG_diff : ∀ y ∈ tubularNbhd Ω r₀, DifferentiableAt ℝ G y := fun y hy =>
    (hG_cd.differentiableOn one_ne_zero).differentiableAt (hopen_tube.mem_nhds hy)
  have hGp_nu : fderiv ℝ G p₀ (ν p₀) = 0 := by
    have hline : HasDerivAt (G ∘ fun s : ℝ => p₀ + s • ν p₀) (fderiv ℝ G p₀ (ν p₀)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => p₀ + s • ν p₀) (ν p₀) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ν p₀)).const_add p₀
      have hG0 : HasFDerivAt G (fderiv ℝ G p₀) (p₀ + (0 : ℝ) • ν p₀) := by
        simpa using (hG_diff p₀ hp_tube).hasFDerivAt
      exact hG0.comp_hasDerivAt 0 h1
    have hev : (G ∘ fun s : ℝ => p₀ + s • ν p₀) =ᶠ[𝓝 (0 : ℝ)] fun _ => ν p₀ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr₀] with s hs
      exact hG_const_line s (by simpa [Real.dist_eq] using hs)
    have hzero : HasDerivAt (fun _ : ℝ => ν p₀) 0 0 := hasDerivAt_const 0 (ν p₀)
    exact hline.unique (hzero.congr_of_eventuallyEq hev)
  have hG_retract : ∀ y ∈ tubularNbhd Ω r₀, G y = G (y - ρ y • G y) := by
    intro y hy
    obtain ⟨q, hq, hyq, hGy⟩ := hrgrad_eq y hy
    have hq_eq : y - ρ y • G y = q := by
      calc y - ρ y • G y = (q + ρ y • ν q) - ρ y • ν q := by rw [hGy]; nth_rw 1 [hyq]
        _ = q := by abel
    rw [hq_eq, hGy]
    have hGq : G (q + (0 : ℝ) • ν q) = ν q := by
      have hfd := ((hν q hq).2 0 (by simpa using hr₀)).2.2
      apply ext_inner_right ℝ
      intro w
      rw [← fderiv_eq_inner_rgrad, hfd, innerSL_apply_apply]
    simpa using hGq.symm
  have hρ_diff : DifferentiableAt ℝ ρ x :=
    (hcd_tube.contDiffAt (hopen_tube.mem_nhds hx)).differentiableAt (by norm_num)
  let π : Cn n → Cn n := fun y => y - ρ y • G y
  have hπ_der : HasFDerivAt π
      (ContinuousLinearMap.id ℝ (Cn n) -
        (ρ x • fderiv ℝ G x + (fderiv ℝ ρ x).smulRight (G x))) x := by
    have hprod : HasFDerivAt (fun y : Cn n => ρ y • G y)
        (ρ x • fderiv ℝ G x + (fderiv ℝ ρ x).smulRight (G x)) x :=
      hρ_diff.hasFDerivAt.smul (hG_diff x hx).hasFDerivAt
    exact (hasFDerivAt_id x).sub hprod
  have hcomp_der : HasFDerivAt (fun y : Cn n => G (π y))
      ((fderiv ℝ G p₀).comp
        (ContinuousLinearMap.id ℝ (Cn n) -
          (ρ x • fderiv ℝ G x + (fderiv ℝ ρ x).smulRight (G x)))) x := by
    have hGp_der : HasFDerivAt G (fderiv ℝ G p₀) (π x) := by
      change HasFDerivAt G (fderiv ℝ G p₀) (x - ρ x • G x)
      rw [hp_eq]
      exact (hG_diff p₀ hp_tube).hasFDerivAt
    exact hGp_der.comp x hπ_der
  have hG_eq_ev : G =ᶠ[𝓝 x] fun y => G (π y) := by
    filter_upwards [hopen_tube.mem_nhds hx] with y hy
    exact hG_retract y hy
  have hfd_eq : fderiv ℝ G x =
      (fderiv ℝ G p₀).comp
        (ContinuousLinearMap.id ℝ (Cn n) -
          (ρ x • fderiv ℝ G x + (fderiv ℝ ρ x).smulRight (G x))) :=
    hG_eq_ev.fderiv_eq.trans hcomp_der.fderiv
  refine ⟨?_, ?_, ?_, ?_, fun w => ?_⟩
  · change x - ρ x • G x ∈ frontier Ω; rw [hp_eq]; exact hp₀
  · change x - ρ x • G x ∈ tubularNbhd Ω r₀; rw [hp_eq]; exact hp_tube
  · change G x = ν (x - ρ x • G x); rw [hp_eq, hGx]
  · change fderiv ℝ G (x - ρ x • G x) (G x) = 0; rw [hp_eq, hGx, hGp_nu]
  · have hw := DFunLike.congr_fun hfd_eq w
    simp only [ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply] at hw
    have hkill : fderiv ℝ G p₀ (fderiv ℝ ρ x w • G x) = 0 := by
      rw [map_smul, hGx, hGp_nu, smul_zero]
    rw [map_sub, map_add, map_smul, hkill, add_zero] at hw
    have hw' : fderiv ℝ G x w =
        fderiv ℝ G p₀ w - ρ x • fderiv ℝ G p₀ (fderiv ℝ G x w) := hw
    rw [show x - signedDist Ω x • rgrad (signedDist Ω) x = p₀ from hp_eq,
      neg_smul, sub_neg_eq_add]
    exact add_eq_of_eq_sub hw'

private lemma rgrad_fderiv_inner_eq_sndFDeriv {ρ : Cn n → ℝ} {U : Set (Cn n)} (hU : IsOpen U)
    (hcd : ContDiffOn ℝ 2 ρ U) {x : Cn n} (hx : x ∈ U) (u v : Cn n) :
    inner ℝ (fderiv ℝ (rgrad ρ) x u) v = fderiv ℝ (fderiv ℝ ρ) x u v := by
  let G := rgrad ρ
  have hG_cd : ContDiffOn ℝ 1 G U := by
    have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ ρ) U := hcd.fderiv_of_isOpen hU (by norm_num)
    exact ((InnerProductSpace.toDual ℝ (Cn n)).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp_contDiffOn
      hfd_cd
  have hG_diff : DifferentiableAt ℝ G x :=
    (hG_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ ρ) x :=
    ((hcd.fderiv_of_isOpen hU (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hx)
  have h1 : HasFDerivAt (fun y : Cn n => fderiv ℝ ρ y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ ρ) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hfd_diff.hasFDerivAt
  have heq : (fun y : Cn n => fderiv ℝ ρ y v) = fun y : Cn n => (innerSL ℝ v) (G y) := by
    funext y
    rw [fderiv_eq_inner_rgrad, real_inner_comm, innerSL_apply_apply]
  have h2 : HasFDerivAt (fun y : Cn n => (innerSL ℝ v) (G y))
      ((innerSL ℝ v).comp (fderiv ℝ G x)) x :=
    (innerSL ℝ v).hasFDerivAt.comp x hG_diff.hasFDerivAt
  rw [heq] at h1
  have hfun := DFunLike.congr_fun (h1.unique h2) u
  simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm] using hfun.symm

private lemma negLogNegSignedDist_leviFormVec_nonneg_on_collar
    {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hne_fr : (frontier Ω).Nonempty)
    (hlevi : IsLeviPseudoconvex Ω)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {ν : Cn n → Cn n}
    (hν : ∀ p ∈ frontier Ω, ‖ν p‖ = 1 ∧ ∀ t : ℝ, |t| < r₀ →
      signedDist Ω (p + t • ν p) = t ∧
      ContDiffAt ℝ 2 (signedDist Ω) (p + t • ν p) ∧
      fderiv ℝ (signedDist Ω) (p + t • ν p) = innerSL ℝ (ν p))
    (hfoot : ∀ x : Cn n, ∃ p ∈ frontier Ω, x = p + signedDist Ω x • ν p) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r₀ ∧
      ContDiffOn ℝ 2 (fun x => -Real.log (-signedDist Ω x)) (Ω ∩ tubularNbhd Ω r₁) ∧
      ∀ x ∈ Ω ∩ tubularNbhd Ω r₁, ∀ v : Cn n,
        0 ≤ leviFormVec (fun y => -Real.log (-signedDist Ω y)) x v := by
  let ρ := signedDist Ω
  let G := rgrad ρ
  have hopen_tube : ∀ r : ℝ, IsOpen (tubularNbhd Ω r) := fun r => by
    have heq : tubularNbhd Ω r = {x : Cn n | bdist Ω x < r} := by
      ext x
      simp [tubularNbhd, hne_fr, abs_signedDist]
    rw [heq]
    exact isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
  have hcd_tube : ContDiffOn ℝ 2 ρ (tubularNbhd Ω r₀) := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := hfoot x
    have h := ((hν q hq).2 (ρ x) hx.2).2.1
    rw [← hxq] at h
    exact h.contDiffWithinAt
  have hG_cd : ContDiffOn ℝ 1 G (tubularNbhd Ω r₀) := by
    have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ ρ) (tubularNbhd Ω r₀) :=
      hcd_tube.fderiv_of_isOpen (hopen_tube r₀) (by norm_num)
    exact ((InnerProductSpace.toDual ℝ (Cn n)).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp_contDiffOn
      hfd_cd
  have hA_cont : ContinuousOn (fun p => ‖fderiv ℝ G p‖) (frontier Ω) := by
    have hc : ContinuousOn (fun p => fderiv ℝ G p) (tubularNbhd Ω r₀) :=
      hG_cd.continuousOn_fderiv_of_isOpen (hopen_tube r₀) le_rfl
    have hsub : frontier Ω ⊆ tubularNbhd Ω r₀ := fun p hp => by
      refine ⟨hne_fr, ?_⟩
      have h0 := ((hν p hp).2 0 (by simpa using hr₀)).1
      simp only [zero_smul, add_zero] at h0
      change |signedDist Ω p| < r₀
      rw [h0, abs_zero]
      exact hr₀
    exact (continuous_norm.comp_continuousOn hc).mono hsub
  have hfr_comp : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb.closure.subset frontier_subset_closure)
  obtain ⟨M₀, hM₀⟩ := hfr_comp.exists_bound_of_continuousOn hA_cont
  let M : ℝ := max M₀ 0
  have hM_bd : ∀ p ∈ frontier Ω, ‖fderiv ℝ G p‖ ≤ M := fun p hp =>
    (le_abs_self _).trans ((hM₀ p hp).trans (le_max_left _ _))
  let r₁ : ℝ := min r₀ (1 / (2 * (M + 1)))
  have hr₁_pos : 0 < r₁ := lt_min hr₀ (by positivity)
  have hr₁_le : r₁ ≤ r₀ := min_le_left _ _
  have htube_sub : tubularNbhd Ω r₁ ⊆ tubularNbhd Ω r₀ := fun x hx =>
    ⟨hx.1, lt_of_lt_of_le hx.2 hr₁_le⟩
  have hmem_iff : ∀ x ∈ tubularNbhd Ω r₀, x ∈ Ω ↔ ρ x < 0 := fun x _ =>
    (signedDist_neg_iff hΩ hne_fr x).symm
  have hf_cd : ContDiffOn ℝ 2 (fun y => -Real.log (-ρ y)) (Ω ∩ tubularNbhd Ω r₁) := by
    intro x hx
    have hρ_neg : ρ x < 0 := (hmem_iff x (htube_sub hx.2)).mp hx.1
    have hneg_pos : 0 < -ρ x := by linarith
    have hcd_ρ : ContDiffAt ℝ 2 ρ x :=
      hcd_tube.contDiffAt ((hopen_tube r₀).mem_nhds (htube_sub hx.2))
    have hlog_cd : ContDiffAt ℝ 2 (fun y : ℝ => -Real.log y) (-ρ x) :=
      (Real.contDiffAt_log.mpr hneg_pos.ne').neg
    exact (hlog_cd.comp x hcd_ρ.neg).contDiffWithinAt
  refine ⟨r₁, hr₁_pos, hr₁_le, hf_cd, fun x hx v => ?_⟩
  have hxΩ : x ∈ Ω := hx.1
  have hx_tube₁ : x ∈ tubularNbhd Ω r₁ := hx.2
  have hx_tube₀ : x ∈ tubularNbhd Ω r₀ := htube_sub hx_tube₁
  have hρ_neg : ρ x < 0 := (hmem_iff x hx_tube₀).mp hxΩ
  set t : ℝ := -ρ x
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have ht_lt : t < r₁ := by
    have habs : |ρ x| < r₁ := hx_tube₁.2
    have : -ρ x = |ρ x| := (abs_of_neg hρ_neg).symm
    dsimp [t]; linarith
  obtain ⟨hp_fr, hp_tube, hGx_eq, hGp_kill, hweing⟩ :=
    rgrad_signedDist_weingarten hr₀ hν hfoot hcd_tube (hopen_tube r₀) hx_tube₀
  set p : Cn n := x - ρ x • G x
  have hρ_at_x : ContDiffAt ℝ 2 ρ x := hcd_tube.contDiffAt ((hopen_tube r₀).mem_nhds hx_tube₀)
  have hρ_at_p : ContDiffAt ℝ 2 ρ p := hcd_tube.contDiffAt ((hopen_tube r₀).mem_nhds hp_tube)
  have hloc_p : IsLocalDefiningFunction 2 Ω p ρ := by
    refine ⟨tubularNbhd Ω r₀, (hopen_tube r₀).mem_nhds hp_tube, hcd_tube, hmem_iff, ?_⟩
    have hfd := ((hν p hp_fr).2 0 (by simpa using hr₀)).2.2
    simp only [zero_smul, add_zero] at hfd
    change fderiv ℝ ρ p ≠ 0
    rw [hfd]
    intro h0
    have hnorm : ‖innerSL ℝ (ν p)‖ = 1 := by
      rw [innerSL_apply_norm]
      exact (hν p hp_fr).1
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hlevi_p : ∀ w : Cn n, dFormReal ρ p w = 0 → 0 ≤ leviFormVec ρ p w :=
    (leviPscAt_iff_leviFormVec ρ p).mp (hlevi p hp_fr ρ hloc_p)
  have hf_open : IsOpen (Ω ∩ tubularNbhd Ω r₁) := hΩ.inter (hopen_tube r₁)
  have hf_at : ContDiffAt ℝ 2 (fun y => -Real.log (-ρ y)) x :=
    hf_cd.contDiffAt (hf_open.mem_nhds hx)
  have h_fderiv_log : fderiv ℝ (fun y => -Real.log (-ρ y)) =ᶠ[𝓝 x]
      fun y => (-ρ y)⁻¹ • fderiv ℝ ρ y := by
    filter_upwards [hf_open.mem_nhds hx] with y hy
    have hρy_neg : ρ y < 0 := (hmem_iff y (htube_sub hy.2)).mp hy.1
    have hρy_cd : ContDiffAt ℝ 2 ρ y :=
      hcd_tube.contDiffAt ((hopen_tube r₀).mem_nhds (htube_sub hy.2))
    have hρy_diff : DifferentiableAt ℝ ρ y := hρy_cd.differentiableAt (by norm_num)
    have hlog_der : HasDerivAt (fun s : ℝ => -Real.log (-s)) ((-ρ y)⁻¹) (ρ y) := by
      have h1 : HasDerivAt (fun s : ℝ => -s) (-1) (ρ y) := (hasDerivAt_id (ρ y)).neg
      have h2 : HasDerivAt Real.log ((-ρ y)⁻¹) (-ρ y) := Real.hasDerivAt_log (by linarith)
      have h3 : HasDerivAt (fun s : ℝ => -Real.log (-s)) (-((-ρ y)⁻¹ * -1)) (ρ y) :=
        (h2.comp (ρ y) h1).neg
      simpa only [mul_neg, mul_one, neg_neg] using h3
    exact (hlog_der.comp_hasFDerivAt y hρy_diff.hasFDerivAt).fderiv
  have h_snd_log : ∀ u : Cn n,
      fderiv ℝ (fderiv ℝ (fun y => -Real.log (-ρ y))) x u u =
        t⁻¹ ^ 2 * (fderiv ℝ ρ x u) ^ 2 + t⁻¹ * fderiv ℝ (fderiv ℝ ρ) x u u := by
    intro u
    rw [h_fderiv_log.fderiv_eq]
    have hρ_diff : DifferentiableAt ℝ ρ x := hρ_at_x.differentiableAt (by norm_num)
    have hinv_der : HasFDerivAt (fun y : Cn n => (-ρ y)⁻¹)
        ((t ^ 2)⁻¹ • fderiv ℝ ρ x) x := by
      have h1 : HasDerivAt (fun s : ℝ => (-s)⁻¹) ((t ^ 2)⁻¹) (ρ x) := by
        have hneg : HasDerivAt (fun s : ℝ => -s) (-1) (ρ x) := (hasDerivAt_id (ρ x)).neg
        have hinv := (hasDerivAt_inv (by linarith : -ρ x ≠ 0)).comp (ρ x) hneg
        simpa [Function.comp_def, t, neg_neg, sq] using hinv
      exact h1.comp_hasFDerivAt x hρ_diff.hasFDerivAt
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ ρ) x :=
      ((hcd_tube.fderiv_of_isOpen (hopen_tube r₀) (by norm_num)).differentiableOn
        one_ne_zero).differentiableAt ((hopen_tube r₀).mem_nhds hx_tube₀)
    have hprod := hinv_der.smul hfd_diff.hasFDerivAt
    have hfd := hprod.fderiv
    change fderiv ℝ (fun y : Cn n => (-ρ y)⁻¹ • fderiv ℝ ρ y) x =
        (-ρ x)⁻¹ • fderiv ℝ (fderiv ℝ ρ) x +
          ((t ^ 2)⁻¹ • fderiv ℝ ρ x).smulRight (fderiv ℝ ρ x) at hfd
    rw [hfd]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, t]
    ring
  let Ap := fderiv ℝ G p
  let Ax := fderiv ℝ G x
  let Q : Cn n →L[ℝ] Cn n := ContinuousLinearMap.id ℝ (Cn n) - t • Ap
  have hAp_symm : ∀ y z : Cn n, inner ℝ (Ap y) z = inner ℝ y (Ap z) := by
    intro y z
    rw [rgrad_fderiv_inner_eq_sndFDeriv (hopen_tube r₀) hcd_tube hp_tube y z,
      hρ_at_p.isSymmSndFDerivAt (by simp) y z,
      ← rgrad_fderiv_inner_eq_sndFDeriv (hopen_tube r₀) hcd_tube hp_tube z y,
      real_inner_comm]
  have hAx_symm : ∀ y z : Cn n, inner ℝ (Ax y) z = inner ℝ y (Ax z) := by
    intro y z
    rw [rgrad_fderiv_inner_eq_sndFDeriv (hopen_tube r₀) hcd_tube hx_tube₀ y z,
      hρ_at_x.isSymmSndFDerivAt (by simp) y z,
      ← rgrad_fderiv_inner_eq_sndFDeriv (hopen_tube r₀) hcd_tube hx_tube₀ z y,
      real_inner_comm]
  have hQ_symm : ∀ y z : Cn n, inner ℝ (Q y) z = inner ℝ y (Q z) := by
    intro y z
    simp only [Q, sub_apply, ContinuousLinearMap.id_apply,
      smul_apply, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hAp_symm y z]
  have hAp_norm : ‖Ap‖ ≤ M := hM_bd p hp_fr
  have htM_le : t * ‖Ap‖ ≤ 1 / 2 := by
    have h1 : t ≤ 1 / (2 * (M + 1)) := le_trans ht_lt.le (min_le_right _ _)
    have h2 : t * ‖Ap‖ ≤ (1 / (2 * (M + 1))) * M :=
      mul_le_mul h1 hAp_norm (norm_nonneg _) (by positivity)
    have h3 : (1 / (2 * (M + 1))) * M ≤ 1 / 2 := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact h2.trans h3
  have hQ_coercive : ∀ u : Cn n, (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ inner ℝ (Q u) u := by
    intro u
    have hcs : |inner ℝ (Ap u) u| ≤ ‖Ap‖ * ‖u‖ ^ 2 := by
      calc |inner ℝ (Ap u) u| ≤ ‖Ap u‖ * ‖u‖ := abs_real_inner_le_norm (Ap u) u
        _ ≤ (‖Ap‖ * ‖u‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (Ap.le_opNorm u) (norm_nonneg _)
        _ = ‖Ap‖ * ‖u‖ ^ 2 := by ring
    have hsub : inner ℝ (Q u) u = ‖u‖ ^ 2 - t * inner ℝ (Ap u) u := by
      simp [Q, inner_sub_left, real_inner_smul_left]
    have hbd : t * inner ℝ (Ap u) u ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      calc t * inner ℝ (Ap u) u ≤ t * |inner ℝ (Ap u) u| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le
        _ ≤ t * (‖Ap‖ * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hcs ht_pos.le
        _ = (t * ‖Ap‖) * ‖u‖ ^ 2 := by ring
        _ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right htM_le (sq_nonneg _)
    linarith
  have hQ_inj : Function.Injective Q := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hle := hQ_coercive u
    rw [hu, inner_zero_left] at hle
    have hu0 : ‖u‖ ^ 2 ≤ 0 := by linarith
    have hu_sq : ‖u‖ ^ 2 = 0 := le_antisymm hu0 (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hu_sq)
  have hQ_surj : Function.Surjective Q :=
    LinearMap.injective_iff_surjective.mp hQ_inj
  have hweing_op : ∀ w : Cn n, Q (Ax w) = Ap w := fun w => hweing w
  have hAx_nu : Ax (G x) = 0 := by
    apply hQ_inj
    rw [hweing_op, map_zero]
    exact hGp_kill
  let νp : Cn n := G x
  have hνp_norm : ‖νp‖ = 1 := by rw [show νp = ν p from hGx_eq]; exact (hν p hp_fr).1
  let α₁ : ℝ := inner ℝ νp v
  let α₂ : ℝ := inner ℝ (Complex.I • νp) v
  let w : Cn n := v - α₁ • νp - α₂ • (Complex.I • νp)
  have hw_nu : inner ℝ νp w = 0 := by
    have h0 : inner ℝ νp (Complex.I • νp) = 0 := real_inner_I_smul_self (𝕜 := ℂ) νp
    simp [w, inner_sub_right, real_inner_smul_right, hνp_norm, h0, α₁]
  have hw_Inu : inner ℝ (Complex.I • νp) w = 0 := by
    have h0 : inner ℝ (Complex.I • νp) νp = 0 := by
      rw [real_inner_comm]; exact real_inner_I_smul_self (𝕜 := ℂ) νp
    have hIn : ‖Complex.I • νp‖ = 1 := by rw [norm_I_smul, hνp_norm]
    simp [w, inner_sub_right, real_inner_smul_right, hIn, h0, α₂]
  have hw_I_nu : inner ℝ νp (Complex.I • w) = 0 := by
    rw [real_inner_I_smul_right, hw_Inu, neg_zero]
  have hw_tan : dFormReal ρ p w = 0 := by
    rw [dFormReal_eq_zero_iff]
    have hfd_p : fderiv ℝ ρ p = innerSL ℝ νp := by
      have h0 := ((hν p hp_fr).2 0 (by simpa using hr₀)).2.2
      simp only [zero_smul, add_zero] at h0
      change fderiv ℝ ρ p = innerSL ℝ νp
      rw [h0, ← hGx_eq]
    rw [hfd_p]
    exact ⟨by simpa [innerSL_apply_apply] using hw_nu,
      by simpa [innerSL_apply_apply] using hw_I_nu⟩
  let u₁ : Cn n := α₂ • (Complex.I • νp) + w
  let u₂ : Cn n := α₁ • (Complex.I • νp) + Complex.I • w
  have hv_eq : v = α₁ • νp + u₁ := by
    simp only [u₁, w]; abel
  have hIv_eq : Complex.I • v = (-α₂) • νp + u₂ := by
    have h1 : Complex.I • v = Complex.I • (α₁ • νp + α₂ • (Complex.I • νp) + w) := by
      congr 1; simp [w]
    have h2 : Complex.I • (α₂ • (Complex.I • νp)) = (-α₂) • νp := by
      rw [smul_comm Complex.I α₂, smul_smul, Complex.I_mul_I, neg_one_smul, neg_smul, smul_neg]
    rw [h1, smul_add, smul_add, smul_comm Complex.I α₁, h2]
    simp only [u₂]; abel
  have hu₁_norm : ‖u₁‖ ^ 2 = α₂ ^ 2 + ‖w‖ ^ 2 := by
    have hperp : inner ℝ (α₂ • (Complex.I • νp)) w = 0 := by
      rw [real_inner_smul_left, hw_Inu, mul_zero]
    dsimp only [u₁]
    rw [norm_add_sq_real, hperp, mul_zero, add_zero, norm_smul, norm_I_smul,
      hνp_norm, mul_one, Real.norm_eq_abs, sq_abs]
  have hu₂_norm : ‖u₂‖ ^ 2 = α₁ ^ 2 + ‖w‖ ^ 2 := by
    have hperp : inner ℝ (α₁ • (Complex.I • νp)) (Complex.I • w) = 0 := by
      rw [real_inner_smul_left, real_inner_I_smul_I_smul, hw_nu, mul_zero]
    dsimp only [u₂]
    rw [norm_add_sq_real, hperp, mul_zero, add_zero, norm_smul, norm_I_smul, norm_I_smul,
      hνp_norm, mul_one, Real.norm_eq_abs, sq_abs]
  have hAx_v : inner ℝ (Ax v) v = inner ℝ (Ax u₁) u₁ := by
    rw [hv_eq, map_add, map_smul, hAx_nu, smul_zero, zero_add,
      inner_add_right, real_inner_smul_right, hAx_symm u₁ νp, hAx_nu, inner_zero_right,
      mul_zero, zero_add]
  have hAx_Iv : inner ℝ (Ax (Complex.I • v)) (Complex.I • v) = inner ℝ (Ax u₂) u₂ := by
    rw [hIv_eq, map_add, map_smul, hAx_nu, smul_zero, zero_add,
      inner_add_right, real_inner_smul_right, hAx_symm u₂ νp, hAx_nu, inner_zero_right,
      mul_zero, zero_add]
  obtain ⟨u₁t, hu₁t⟩ := hQ_surj u₁
  obtain ⟨u₂t, hu₂t⟩ := hQ_surj u₂
  have htAx_u₁ : t • Ax u₁ = u₁t - u₁ := by
    apply hQ_inj
    rw [map_sub, map_smul, hweing_op u₁, hu₁t]
    have hQdef : Q u₁ = u₁ - t • Ap u₁ := rfl
    rw [hQdef]
    abel
  have htAx_u₂ : t • Ax u₂ = u₂t - u₂ := by
    apply hQ_inj
    rw [map_sub, map_smul, hweing_op u₂, hu₂t]
    have hQdef : Q u₂ = u₂ - t • Ap u₂ := rfl
    rw [hQdef]
    abel
  have hterm₁ : t * inner ℝ (Ax u₁) u₁ = inner ℝ u₁t (Q u₁t) - α₂ ^ 2 - ‖w‖ ^ 2 := by
    calc t * inner ℝ (Ax u₁) u₁
        = inner ℝ (t • Ax u₁) u₁ := (real_inner_smul_left _ _ _).symm
      _ = inner ℝ (u₁t - u₁) u₁ := by rw [htAx_u₁]
      _ = inner ℝ u₁t u₁ - inner ℝ u₁ u₁ := inner_sub_left _ _ _
      _ = inner ℝ u₁t (Q u₁t) - ‖u₁‖ ^ 2 := by rw [hu₁t, real_inner_self_eq_norm_sq]
      _ = inner ℝ u₁t (Q u₁t) - α₂ ^ 2 - ‖w‖ ^ 2 := by rw [hu₁_norm]; ring
  have hterm₂ : t * inner ℝ (Ax u₂) u₂ = inner ℝ u₂t (Q u₂t) - α₁ ^ 2 - ‖w‖ ^ 2 := by
    calc t * inner ℝ (Ax u₂) u₂
        = inner ℝ (t • Ax u₂) u₂ := (real_inner_smul_left _ _ _).symm
      _ = inner ℝ (u₂t - u₂) u₂ := by rw [htAx_u₂]
      _ = inner ℝ u₂t u₂ - inner ℝ u₂ u₂ := inner_sub_left _ _ _
      _ = inner ℝ u₂t (Q u₂t) - ‖u₂‖ ^ 2 := by rw [hu₂t, real_inner_self_eq_norm_sq]
      _ = inner ℝ u₂t (Q u₂t) - α₁ ^ 2 - ‖w‖ ^ 2 := by rw [hu₂_norm]; ring
  have hineq₁ : t * inner ℝ (Ap w) w ≤ inner ℝ u₁t (Q u₁t) - ‖w‖ ^ 2 := by
    have hpos : 0 ≤ inner ℝ (Q (u₁t - w)) (u₁t - w) :=
      le_trans (mul_nonneg (by norm_num) (sq_nonneg _)) (hQ_coercive (u₁t - w))
    have hQuw : inner ℝ (Q u₁t) w = ‖w‖ ^ 2 := by
      rw [hu₁t]
      dsimp only [u₁]
      rw [inner_add_left, real_inner_smul_left, hw_Inu, mul_zero, zero_add,
        real_inner_self_eq_norm_sq]
    have hQww : inner ℝ (Q w) w = ‖w‖ ^ 2 - t * inner ℝ (Ap w) w := by
      simp [Q, inner_sub_left, real_inner_smul_left]
    have hexp : inner ℝ (Q (u₁t - w)) (u₁t - w) =
        inner ℝ u₁t (Q u₁t) - ‖w‖ ^ 2 - t * inner ℝ (Ap w) w := by
      have hsplit : inner ℝ (Q (u₁t - w)) (u₁t - w) =
          inner ℝ (Q u₁t) u₁t - inner ℝ (Q u₁t) w - inner ℝ (Q w) u₁t + inner ℝ (Q w) w := by
        rw [map_sub, inner_sub_left (Q u₁t) (Q w) (u₁t - w),
          inner_sub_right (Q u₁t) u₁t w, inner_sub_right (Q w) u₁t w]
        ring
      have hsym : inner ℝ (Q w) u₁t = ‖w‖ ^ 2 := by
        calc inner ℝ (Q w) u₁t = inner ℝ w (Q u₁t) := hQ_symm w u₁t
          _ = inner ℝ (Q u₁t) w := real_inner_comm _ _
          _ = ‖w‖ ^ 2 := hQuw
      rw [hsplit, real_inner_comm (Q u₁t) u₁t, hQuw, hsym, hQww]
      ring
    linarith
  have hineq₂ : t * inner ℝ (Ap (Complex.I • w)) (Complex.I • w) ≤ inner ℝ u₂t (Q u₂t) - ‖w‖ ^ 2 := by
    have hpos : 0 ≤ inner ℝ (Q (u₂t - Complex.I • w)) (u₂t - Complex.I • w) :=
      le_trans (mul_nonneg (by norm_num) (sq_nonneg _)) (hQ_coercive (u₂t - Complex.I • w))
    have hQuw : inner ℝ (Q u₂t) (Complex.I • w) = ‖w‖ ^ 2 := by
      rw [hu₂t]
      dsimp only [u₂]
      rw [inner_add_left, real_inner_smul_left, real_inner_I_smul_I_smul, hw_nu, mul_zero,
        zero_add, real_inner_self_eq_norm_sq, norm_I_smul]
    have hQww : inner ℝ (Q (Complex.I • w)) (Complex.I • w) =
        ‖w‖ ^ 2 - t * inner ℝ (Ap (Complex.I • w)) (Complex.I • w) := by
      simp [Q, inner_sub_left, real_inner_smul_left, norm_I_smul]
    have hexp : inner ℝ (Q (u₂t - Complex.I • w)) (u₂t - Complex.I • w) =
        inner ℝ u₂t (Q u₂t) - ‖w‖ ^ 2 - t * inner ℝ (Ap (Complex.I • w)) (Complex.I • w) := by
      have hsplit : inner ℝ (Q (u₂t - Complex.I • w)) (u₂t - Complex.I • w) =
          inner ℝ (Q u₂t) u₂t - inner ℝ (Q u₂t) (Complex.I • w) -
            inner ℝ (Q (Complex.I • w)) u₂t + inner ℝ (Q (Complex.I • w)) (Complex.I • w) := by
        rw [map_sub, inner_sub_left (Q u₂t) (Q (Complex.I • w)) (u₂t - Complex.I • w),
          inner_sub_right (Q u₂t) u₂t (Complex.I • w),
          inner_sub_right (Q (Complex.I • w)) u₂t (Complex.I • w)]
        ring
      have hsym : inner ℝ (Q (Complex.I • w)) u₂t = ‖w‖ ^ 2 := by
        calc inner ℝ (Q (Complex.I • w)) u₂t = inner ℝ (Complex.I • w) (Q u₂t) :=
              hQ_symm (Complex.I • w) u₂t
          _ = inner ℝ (Q u₂t) (Complex.I • w) := real_inner_comm _ _
          _ = ‖w‖ ^ 2 := hQuw
      rw [hsplit, real_inner_comm (Q u₂t) u₂t, hQuw, hsym, hQww]
      ring
    linarith
  have hfd_x_v : fderiv ℝ ρ x v = α₁ := by
    rw [fderiv_eq_inner_rgrad]
  have hfd_x_Iv : fderiv ℝ ρ x (Complex.I • v) = -α₂ := by
    rw [fderiv_eq_inner_rgrad]
    exact real_inner_I_smul_right νp v
  have hlevi_p_w : 0 ≤ inner ℝ (Ap w) w + inner ℝ (Ap (Complex.I • w)) (Complex.I • w) := by
    have h0 := hlevi_p w hw_tan
    rw [leviFormVec_eq_hessian ρ p hρ_at_p w,
      ← rgrad_fderiv_inner_eq_sndFDeriv (hopen_tube r₀) hcd_tube hp_tube w w,
      ← rgrad_fderiv_inner_eq_sndFDeriv (hopen_tube r₀) hcd_tube hp_tube
        (Complex.I • w) (Complex.I • w)] at h0
    linarith
  have h4t2 : 4 * t ^ 2 * leviFormVec (fun y => -Real.log (-ρ y)) x v =
      (fderiv ℝ ρ x v) ^ 2 + (fderiv ℝ ρ x (Complex.I • v)) ^ 2 +
        t * (inner ℝ (Ax v) v + inner ℝ (Ax (Complex.I • v)) (Complex.I • v)) := by
    rw [leviFormVec_eq_hessian _ x hf_at v, h_snd_log v, h_snd_log (Complex.I • v),
      ← rgrad_fderiv_inner_eq_sndFDeriv (hopen_tube r₀) hcd_tube hx_tube₀ v v,
      ← rgrad_fderiv_inner_eq_sndFDeriv (hopen_tube r₀) hcd_tube hx_tube₀
        (Complex.I • v) (Complex.I • v)]
    field_simp [ht_pos.ne']
    ring
  have hnonneg_prod : 0 ≤ 4 * t ^ 2 * leviFormVec (fun y => -Real.log (-ρ y)) x v := by
    rw [h4t2, hfd_x_v, hfd_x_Iv, hAx_v, hAx_Iv, mul_add, hterm₁, hterm₂]
    have h1 := mul_nonneg ht_pos.le hlevi_p_w
    linarith
  have h4t2_pos : 0 < 4 * t ^ 2 := by positivity
  exact nonneg_of_mul_nonneg_right hnonneg_prod h4t2_pos

/-- **Direction `(←)` of `found:levi-pseudoconvex-domain` (b):**
For a bounded open set `Ω ⊆ ℂⁿ` with `C²` boundary (`HasCkBoundary 2 Ω`),
`IsLeviPseudoconvex Ω → IsPseudoconvex Ω`. -/
theorem isPseudoconvex_of_isLeviPseudoconvex {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hCk : HasCkBoundary 2 Ω)
    (hlevi : IsLeviPseudoconvex Ω) : IsPseudoconvex Ω := by
  classical
  by_cases hne : Ω.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isPseudoconvex_empty
  by_cases hn : 1 ≤ n
  swap
  · have hn0 : n = 0 := by omega
    subst hn0
    refine ⟨hΩ, fun _ => 0, isContinuousPSH_const Ω 0, fun c => ?_⟩
    exact (Set.toFinite _).isCompact
  have hne_fr : (frontier Ω).Nonempty := frontier_nonempty_of_bounded_nonempty hn hb hne
  obtain ⟨r₀, hr₀, ν, hν, hfoot⟩ := Paper.lem_18_18_8 hΩ hb 2 le_rfl hCk
  have hfoot' : ∀ x : Cn n, ∃ p ∈ frontier Ω, x = p + signedDist Ω x • ν p := hfoot hne_fr
  obtain ⟨r₁, hr₁_pos, _, hf_cd, hf_levi⟩ :=
    negLogNegSignedDist_leviFormVec_nonneg_on_collar hΩ hb hne_fr hlevi hr₀ hν hfoot'
  let c₀ : ℝ := -Real.log (r₁ / 2)
  let χ : ℝ → ℝ := fun s => (max (s - c₀) 0) ^ 3
  have hχ_cd : ContDiff ℝ 2 χ :=
    contDiff_max_zero_cube.comp (contDiff_id.sub contDiff_const)
  let u : Cn n → ℝ := fun z => if z ∈ Ω ∩ tubularNbhd Ω r₁ then χ (-Real.log (-signedDist Ω z)) else 0
  have hopen_tube1 : IsOpen (tubularNbhd Ω r₁) := by
    have heq : tubularNbhd Ω r₁ = {x : Cn n | bdist Ω x < r₁} := by
      ext x; simp [tubularNbhd, hne_fr, abs_signedDist]
    rw [heq]
    exact isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
  have hu_eq_zero_deep : ∀ z ∈ Ω, r₁ / 2 < bdist Ω z → u z = 0 := by
    intro z hzΩ hbd
    by_cases hmem : z ∈ Ω ∩ tubularNbhd Ω r₁
    · simp only [u, hmem, ↓reduceIte]
      have hs : -signedDist Ω z = bdist Ω z := by
        have := abs_signedDist Ω z
        have hneg : signedDist Ω z < 0 := (signedDist_neg_iff hΩ hne_fr z).mpr hzΩ
        rw [abs_of_neg hneg] at this
        exact this
      have hle : -Real.log (-signedDist Ω z) ≤ c₀ := by
        rw [hs]
        dsimp [c₀]
        linarith [Real.log_le_log (half_pos hr₁_pos) hbd.le]
      have hsub : -Real.log (-signedDist Ω z) - c₀ ≤ 0 := by linarith
      dsimp only [χ]
      rw [max_eq_right hsub, zero_pow (by decide)]
    · simp only [u, hmem, ↓reduceIte]
  have hu_c2 : ContDiffOn ℝ 2 u Ω := by
    intro z hzΩ
    by_cases hz_lt : bdist Ω z < r₁
    · have hz_mem : z ∈ Ω ∩ tubularNbhd Ω r₁ := ⟨hzΩ, hne_fr, by simpa [abs_signedDist] using hz_lt⟩
      have hopen : IsOpen (Ω ∩ tubularNbhd Ω r₁) := hΩ.inter hopen_tube1
      have hu_cd_near : ContDiffAt ℝ 2 (fun y => χ (-Real.log (-signedDist Ω y))) z :=
        hχ_cd.contDiffAt.comp z (hf_cd.contDiffAt (hopen.mem_nhds hz_mem))
      have hev : u =ᶠ[𝓝 z] fun y => χ (-Real.log (-signedDist Ω y)) := by
        filter_upwards [hopen.mem_nhds hz_mem] with y hy
        simp only [u, hy, ↓reduceIte]
      exact (hu_cd_near.congr_of_eventuallyEq hev).contDiffWithinAt
    · push Not at hz_lt
      have hopen_deep : IsOpen {y : Cn n | r₁ / 2 < bdist Ω y} :=
        isOpen_lt continuous_const (Metric.continuous_infDist_pt _)
      have hz_deep : z ∈ Ω ∩ {y : Cn n | r₁ / 2 < bdist Ω y} :=
        ⟨hzΩ, lt_of_lt_of_le (half_lt_self hr₁_pos) hz_lt⟩
      have hev : u =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [(hΩ.inter hopen_deep).mem_nhds hz_deep] with y hy
        exact hu_eq_zero_deep y hy.1 hy.2
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have hu_levi : ∀ z ∈ Ω, ∀ v : Cn n, 0 ≤ leviFormVec u z v := by
    intro z hzΩ v
    by_cases hz_lt : bdist Ω z < r₁
    · have hz_mem : z ∈ Ω ∩ tubularNbhd Ω r₁ := ⟨hzΩ, hne_fr, by simpa [abs_signedDist] using hz_lt⟩
      have hopen : IsOpen (Ω ∩ tubularNbhd Ω r₁) := hΩ.inter hopen_tube1
      have hlevi_eq : leviFormVec u z v =
          leviFormVec (χ ∘ fun y => -Real.log (-signedDist Ω y)) z v := by
        have hfd_eq : fderiv ℝ u =ᶠ[𝓝 z] fderiv ℝ (χ ∘ fun y => -Real.log (-signedDist Ω y)) := by
          filter_upwards [hopen.mem_nhds hz_mem] with y hy
          have hev_y : u =ᶠ[𝓝 y] (χ ∘ fun w => -Real.log (-signedDist Ω w)) := by
            filter_upwards [hopen.mem_nhds hy] with w hw
            simp only [u, Function.comp_def, hw, ↓reduceIte]
          exact hev_y.fderiv_eq
        rw [leviFormVec_eq_hessian u z (hu_c2.contDiffAt (hΩ.mem_nhds hzΩ)) v,
          leviFormVec_eq_hessian _ z
            (hχ_cd.contDiffAt.comp z (hf_cd.contDiffAt (hopen.mem_nhds hz_mem))) v,
          hfd_eq.fderiv_eq]
      rw [hlevi_eq, ← leviAt_cplx_re_eq_leviFormVec]
      have hchain := leviAt_cplx_comp_real_re (F := fun y => -Real.log (-signedDist Ω y))
        hχ_cd.contDiffAt (hf_cd.contDiffAt (hopen.mem_nhds hz_mem)) v
      rw [hchain, leviAt_cplx_re_eq_leviFormVec]
      have hχ_d1 : 0 ≤ deriv χ (-Real.log (-signedDist Ω z)) := by
        have hcomp : deriv χ (-Real.log (-signedDist Ω z)) =
            deriv (fun s : ℝ => (max s 0) ^ 3) (-Real.log (-signedDist Ω z) - c₀) := by
          have hsub_d := (hasDerivAt_id (-Real.log (-signedDist Ω z))).sub_const c₀
          have hd := ((contDiff_max_zero_cube.differentiable (by norm_num) _).hasDerivAt).comp _
            hsub_d
          change HasDerivAt χ (deriv (fun s : ℝ => (max s 0) ^ 3)
            (-Real.log (-signedDist Ω z) - c₀) * 1) (-Real.log (-signedDist Ω z)) at hd
          simpa only [mul_one] using hd.deriv
        rw [hcomp, deriv_max_zero_cube]
        positivity
      have hχ_d2 : 0 ≤ deriv (deriv χ) (-Real.log (-signedDist Ω z)) := by
        have hfn : deriv χ = fun s : ℝ => deriv (fun x : ℝ => (max x 0) ^ 3) (s - c₀) := by
          funext s
          have hd := ((contDiff_max_zero_cube.differentiable (by norm_num) _).hasDerivAt).comp s
            ((hasDerivAt_id s).sub_const c₀)
          change HasDerivAt χ (deriv (fun x : ℝ => (max x 0) ^ 3) (s - c₀) * 1) s at hd
          simpa only [mul_one] using hd.deriv
        rw [hfn]
        have hfn2 : (fun s : ℝ => deriv (fun x : ℝ => (max x 0) ^ 3) (s - c₀)) =
            fun s : ℝ => 3 * (max (s - c₀) 0) ^ 2 := by
          funext s; exact deriv_max_zero_cube (s - c₀)
        rw [hfn2]
        have hcomp : deriv (fun s : ℝ => 3 * (max (s - c₀) 0) ^ 2) (-Real.log (-signedDist Ω z)) =
            deriv (fun s : ℝ => 3 * (max s 0) ^ 2) (-Real.log (-signedDist Ω z) - c₀) := by
          have hd := (((contDiff_const (c := (3 : ℝ))).mul contDiff_max_zero_sq).differentiable
            (by norm_num) (-Real.log (-signedDist Ω z) - c₀)).hasDerivAt.comp
            (-Real.log (-signedDist Ω z))
            ((hasDerivAt_id (-Real.log (-signedDist Ω z))).sub_const c₀)
          change HasDerivAt (fun s : ℝ => 3 * (max (s - c₀) 0) ^ 2)
            (deriv (fun s : ℝ => 3 * (max s 0) ^ 2) (-Real.log (-signedDist Ω z) - c₀) * 1)
            (-Real.log (-signedDist Ω z)) at hd
          simpa only [mul_one] using hd.deriv
        rw [hcomp]
        have h2 := deriv2_max_zero_cube (-Real.log (-signedDist Ω z) - c₀)
        rw [funext deriv_max_zero_cube] at h2
        rw [h2]
        exact mul_nonneg (by norm_num) (le_max_right _ _)
      exact add_nonneg (mul_nonneg hχ_d1 (hf_levi z hz_mem v)) (mul_nonneg hχ_d2 (sq_nonneg _))
    · push Not at hz_lt
      have hopen_deep : IsOpen {y : Cn n | r₁ / 2 < bdist Ω y} :=
        isOpen_lt continuous_const (Metric.continuous_infDist_pt _)
      have hz_deep : z ∈ Ω ∩ {y : Cn n | r₁ / 2 < bdist Ω y} :=
        ⟨hzΩ, lt_of_lt_of_le (half_lt_self hr₁_pos) hz_lt⟩
      rw [leviFormVec_eq_hessian u z (hu_c2.contDiffAt (hΩ.mem_nhds hzΩ)) v]
      have hfd : fderiv ℝ u =ᶠ[𝓝 z] fun _ => (0 : Cn n →L[ℝ] ℝ) := by
        filter_upwards [(hΩ.inter hopen_deep).mem_nhds hz_deep] with y hy
        have hev_y : u =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
          filter_upwards [(hΩ.inter hopen_deep).mem_nhds hy] with w hw
          exact hu_eq_zero_deep w hw.1 hw.2
        exact hev_y.fderiv_eq.trans (hasFDerivAt_const (0 : ℝ) y).fderiv
      rw [hfd.fderiv_eq, (hasFDerivAt_const (0 : Cn n →L[ℝ] ℝ) z).fderiv]
      simp
  have hu_psh : IsContinuousPSH Ω u := by
    rw [Catlin.Cited.pshHessian_isContinuousPSH_iff hΩ hu_c2]
    intro z hz
    have hPsh : C84.IsPshOn Ω u := by
      refine ⟨hu_c2, fun z hz ξ => ?_⟩
      change 0 ≤ (leviAt (cplx u) z ξ ξ).re
      rw [leviAt_cplx_re_eq_leviFormVec]
      exact hu_levi z hz ξ
    exact Catlin.Cited.pshHessian_posSemidef_of_isPshOn hΩ hPsh hz
  refine ⟨hΩ, u, hu_psh, fun c => ?_⟩
  let C : ℝ := max c 0
  let δc : ℝ := Real.exp (-c₀ - C ^ (1 / 3 : ℝ))
  have hδc_pos : 0 < δc := Real.exp_pos _
  have h_sub : {z : Cn n | z ∈ Ω ∧ u z ≤ c} ⊆ {z ∈ closure Ω | δc ≤ bdist Ω z} := by
    intro z ⟨hzΩ, huc⟩
    refine ⟨subset_closure hzΩ, ?_⟩
    by_cases hlt : bdist Ω z < r₁
    · have hz_mem : z ∈ Ω ∩ tubularNbhd Ω r₁ := ⟨hzΩ, hne_fr, by simpa [abs_signedDist] using hlt⟩
      have hs : -signedDist Ω z = bdist Ω z := by
        have := abs_signedDist Ω z
        have hneg : signedDist Ω z < 0 := (signedDist_neg_iff hΩ hne_fr z).mpr hzΩ
        rw [abs_of_neg hneg] at this
        exact this
      have hχ_le : (max (-Real.log (bdist Ω z) - c₀) 0) ^ 3 ≤ C := by
        have hu_val : u z = (max (-Real.log (bdist Ω z) - c₀) 0) ^ 3 := by
          simp only [u, χ, hz_mem, ↓reduceIte, hs]
        rw [← hu_val]
        exact huc.trans (le_max_left _ _)
      have hmax_le : max (-Real.log (bdist Ω z) - c₀) 0 ≤ C ^ (1 / 3 : ℝ) := by
        have h0 : 0 ≤ max (-Real.log (bdist Ω z) - c₀) 0 := le_max_right _ _
        calc max (-Real.log (bdist Ω z) - c₀) 0
            = ((max (-Real.log (bdist Ω z) - c₀) 0) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
                norm_num
          _ ≤ C ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (pow_nonneg h0 3) hχ_le (by norm_num)
      have hlog_le : -Real.log (bdist Ω z) ≤ c₀ + C ^ (1 / 3 : ℝ) := by
        linarith [le_max_left (-Real.log (bdist Ω z) - c₀) 0]
      have hbd_pos : 0 < bdist Ω z := by
        have hz_nfr : z ∉ frontier Ω := by rw [hΩ.frontier_eq]; exact fun h => h.2 hzΩ
        rcases eq_or_lt_of_le (Metric.infDist_nonneg : 0 ≤ bdist Ω z) with h0 | hp
        · exact False.elim (hz_nfr ((isClosed_frontier.mem_iff_infDist_zero hne_fr).mpr h0.symm))
        · exact hp
      rw [← Real.log_le_log_iff hδc_pos hbd_pos]
      dsimp [δc]
      rw [Real.log_exp]
      linarith
    · push Not at hlt
      have hC_nn : 0 ≤ C := le_max_right _ _
      have hpow_nn : 0 ≤ C ^ (1 / 3 : ℝ) := Real.rpow_nonneg hC_nn _
      have hδc_le : δc ≤ r₁ / 2 := by
        dsimp [δc, c₀]
        calc Real.exp (-(-Real.log (r₁ / 2)) - C ^ (1 / 3 : ℝ))
            = Real.exp (Real.log (r₁ / 2) - C ^ (1 / 3 : ℝ)) := by ring_nf
          _ ≤ Real.exp (Real.log (r₁ / 2)) := Real.exp_le_exp.mpr (by linarith)
          _ = r₁ / 2 := Real.exp_log (half_pos hr₁_pos)
      exact hδc_le.trans ((half_lt_self hr₁_pos).le.trans hlt)
  have hcl_comp : IsCompact {z ∈ closure Ω | δc ≤ bdist Ω z} := by
    have hcl_c : IsCompact (closure Ω) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
    have hclosed : IsClosed {z : Cn n | z ∈ closure Ω ∧ δc ≤ bdist Ω z} :=
      isClosed_closure.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
    exact hcl_c.of_isClosed_subset hclosed (fun _ hx => hx.1)
  have h_closed_sub : IsClosed {z : Cn n | z ∈ Ω ∧ u z ≤ c} := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    have hz_in : z ∈ {w ∈ closure Ω | δc ≤ bdist Ω w} :=
      (hcl_comp.isClosed.closure_subset_iff.mpr h_sub) hz
    have hz_nfr : z ∉ frontier Ω := by
      intro hfr
      have h0 : bdist Ω z = 0 := (isClosed_frontier.mem_iff_infDist_zero hne_fr).mp hfr
      linarith [hz_in.2]
    have hzΩ : z ∈ Ω := by
      have h := hz_in.1
      rw [hΩ.frontier_eq] at hz_nfr
      exact by_contra fun hnot => hz_nfr ⟨h, hnot⟩
    refine ⟨hzΩ, ?_⟩
    obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hz
    have hu_tend : Tendsto (u ∘ seq) atTop (𝓝 (u z)) :=
      (hu_c2.continuousOn z hzΩ).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hseq_tend, Eventually.of_forall fun k => (hseq_mem k).1⟩)
    exact le_of_tendsto hu_tend (Eventually.of_forall fun k => (hseq_mem k).2)
  exact hcl_comp.of_isClosed_subset h_closed_sub h_sub

end LeviToExhaustion

section NegLogBdist

variable {n : ℕ}

private noncomputable def cn1Proj0L : Cn 1 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun w => w 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun w => by
      rw [one_mul]
      calc ‖w 0‖ = dist (w 0) 0 := (dist_zero_right _).symm
        _ ≤ dist w 0 := PiLp.dist_apply_le w 0 0
        _ = ‖w‖ := dist_zero_right _)

private noncomputable def cToCn1 (z : ℂ) : Cn 1 :=
  (WithLp.equiv 2 (Fin 1 → ℂ)).symm (fun _ => z)

@[simp] private lemma cn1Proj0L_cToCn1 (z : ℂ) : cn1Proj0L (cToCn1 z) = z := rfl

private lemma cToCn1_add (z w : ℂ) : cToCn1 (z + w) = cToCn1 z + cToCn1 w := by
  ext i; rfl

private lemma cToCn1_smul (ζ z : ℂ) : cToCn1 (ζ * z) = ζ • cToCn1 z := by
  ext i; rfl

private lemma bdist_pos_of_mem_open {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (hne_fr : (frontier Ω).Nonempty) {z : Cn n} (hz : z ∈ Ω) :
    0 < bdist Ω z := by
  have hz_nfr : z ∉ frontier Ω := by
    rw [hΩ.frontier_eq]
    exact fun h => h.2 hz
  rcases eq_or_lt_of_le (Metric.infDist_nonneg : 0 ≤ bdist Ω z) with h0 | hp
  · exact False.elim (hz_nfr ((isClosed_frontier.mem_iff_infDist_zero hne_fr).mpr h0.symm))
  · exact hp

private lemma negLogBdist_continuousOn {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (hne_fr : (frontier Ω).Nonempty) :
    ContinuousOn (fun z => -Real.log (bdist Ω z)) Ω := by
  intro z hz
  have hpos := bdist_pos_of_mem_open hΩ hne_fr hz
  have hc : ContinuousAt (fun y : Cn n => -Real.log (bdist Ω y)) z :=
    (((Metric.continuous_infDist_pt (frontier Ω)).continuousAt).log hpos.ne').neg
  exact hc.continuousWithinAt

private lemma norm_add_sq_complex (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (star a * b).re := by
  rw [← Complex.normSq_eq_norm_sq (a + b), ← Complex.normSq_eq_norm_sq a,
    ← Complex.normSq_eq_norm_sq b]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma integral_norm_add_exp_sq (z₀ : ℂ) (ρ : ℝ) :
    (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      ‖z₀‖ ^ 2 + ρ ^ 2 := by
  have heq : ∀ θ : ℝ,
      ‖z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
        (‖z₀‖ ^ 2 + ρ ^ 2) +
          2 * (((star z₀ * (ρ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I) ^ 1).re) := by
    intro θ
    have hnorm : ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 = ρ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
    rw [norm_add_sq_complex, hnorm, pow_one, mul_assoc]
  simp_rw [heq]
  have hint1 : IntervalIntegrable (fun _ : ℝ => ‖z₀‖ ^ 2 + ρ ^ 2) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable
      (fun θ : ℝ => 2 * ((star z₀ * (ρ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I) ^ 1).re)
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul,
    CConvexGromov.Standard.Mkh.integral_re_mul_exp_pow (star z₀ * (ρ : ℂ)) 1 one_ne_zero,
    mul_zero, add_zero, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- Maximum principle on holomorphic discs for `IsContinuousPSH`: a continuous plurisubharmonic
function on an open set `Ω` attains a value at least `u (γ ζ₀)` on the unit circle `‖ζ‖ = 1` for
every entire map `γ : ℂ → ℂⁿ` carrying the closed unit disc into `Ω`. -/
private theorem isContinuousPSH_max_holomorphic {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {u : Cn n → ℝ} (hu : IsContinuousPSH Ω u)
    {γ : ℂ → Cn n} (hγ : Differentiable ℂ γ)
    (hγ_mem : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → γ ζ ∈ Ω)
    {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ ≤ 1) :
    ∃ ζ₁ : ℂ, ‖ζ₁‖ = 1 ∧ u (γ ζ₀) ≤ u (γ ζ₁) := by
  let K : Set (Cn n) := γ '' Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).image hγ.continuous
  have hK_sub : K ⊆ Ω := by
    rintro x ⟨ζ, hζ, rfl⟩
    exact hγ_mem ζ (by simpa [Metric.mem_closedBall, dist_zero_right] using hζ)
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := hK.exists_cthickening_subset_open hΩ hK_sub
  let K₂ : Set (Cn n) := Metric.cthickening ε₀ K
  have hK₂ : IsCompact K₂ := hK.cthickening
  have hu_uc : UniformContinuousOn u K₂ := hK₂.uniformContinuousOn_of_continuous (hu.1.mono hε₀_sub)
  have hu_sph : ContinuousOn (fun ζ : ℂ => u (γ ζ)) (Metric.sphere (0 : ℂ) 1) := by
    refine hu.1.comp hγ.continuous.continuousOn fun ζ hζ => ?_
    exact hγ_mem ζ (le_of_eq (by simpa [Metric.mem_sphere, dist_zero_right] using hζ))
  have hsph_ne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  obtain ⟨ζ₁, hζ₁_sph, hζ₁_max⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn hsph_ne hu_sph
  have hζ₁_norm : ‖ζ₁‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ₁_sph
  refine ⟨ζ₁, hζ₁_norm, le_of_forall_pos_le_add fun ε' hε' => ?_⟩
  let η : ℝ := ε' / 3
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hu_uc η hη_pos
  let ε : ℝ := min (ε₀ / 2) (δ₁ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀_pos) (half_pos hδ₁_pos)
  have h2ε_le : 2 * ε ≤ ε₀ := by linarith [min_le_left (ε₀ / 2) (δ₁ / 2)]
  have hKD : Metric.cthickening (2 * ε) K ⊆ Ω :=
    (Metric.cthickening_mono h2ε_le K).trans hε₀_sub
  obtain ⟨uε, huε_cd, huε_app, huε_sub⟩ :=
    Paper.lem_18_23_16 Ω u hu K hK ε hε_pos hKD
  have huε_close : ∀ x ∈ K, |uε x - u x| ≤ η := by
    intro x hx
    refine huε_app x (Metric.self_subset_cthickening _ hx) η fun y hyx => ?_
    have hy_K₂ : y ∈ K₂ := by
      refine Metric.cthickening_mono h2ε_le K ?_
      exact Metric.mem_cthickening_of_dist_le y x (2 * ε) K hx (by linarith)
    have hx_K₂ : x ∈ K₂ := Metric.self_subset_cthickening _ hx
    have hlt : dist y x < δ₁ := by
      have hε_le : ε ≤ δ₁ / 2 := min_le_right _ _
      linarith
    exact (hδ₁ y hy_K₂ x hx_K₂ hlt).le
  let Uε : Set (Cn n) := Metric.thickening ε K
  have hUε_open : IsOpen Uε := Metric.isOpen_thickening
  have hUε_c2 : ContDiffOn ℝ 2 uε Uε :=
    (huε_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  have hUε_psh : IsContinuousPSH Uε uε := by
    refine ⟨huε_cd.continuous.continuousOn, fun a b hab => ?_⟩
    exact huε_sub a b fun ζ hζ => Metric.thickening_subset_cthickening ε K (hab ζ hζ)
  have hUε_pshOn : C84.IsPshOn Uε uε :=
    (Catlin.Cited.pshHessian_isContinuousPSH_iff_isPshOn hUε_open hUε_c2).mp hUε_psh
  let F : Cn 1 → Cn n := γ ∘ cn1Proj0L
  have hF_diff : Differentiable ℂ F := hγ.comp cn1Proj0L.differentiable
  let V₁ : Set (Cn 1) := F ⁻¹' Uε
  have hV₁_open : IsOpen V₁ := hUε_open.preimage hF_diff.continuous
  have hF_pshOn : C84.IsPshOn V₁ (uε ∘ F) :=
    Catlin.Cited.pshHolomorphicPullback_comp hV₁_open hUε_open hF_diff.differentiableOn
      (fun _ hx => hx) hUε_pshOn
  have hF_psh : IsContinuousPSH V₁ (uε ∘ F) :=
    (Catlin.Cited.pshHessian_isContinuousPSH_iff_isPshOn hV₁_open hF_pshOn.1).mpr hF_pshOn
  let hfun : ℂ → ℝ := fun ζ => uε (γ ζ) + η * ‖ζ‖ ^ 2
  have hh_cont : Continuous hfun := by
    refine (huε_cd.continuous.comp hγ.continuous).add (continuous_const.mul ?_)
    fun_prop
  obtain ⟨zm, hzm_ball, hzm_max⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn ⟨0, by simp⟩ hh_cont.continuousOn
  have hzm_le : ‖zm‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hzm_ball
  have hzm_norm : ‖zm‖ = 1 := by
    by_contra hne1
    have hlt1 : ‖zm‖ < 1 := lt_of_le_of_ne hzm_le hne1
    let ρ : ℝ := (1 - ‖zm‖) / 2
    have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
    have hdisc : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → cToCn1 zm + ζ • cToCn1 ρ ∈ V₁ := by
      intro ζ hζ
      have harg : ‖zm + (ρ : ℂ) * ζ‖ ≤ 1 := by
        calc ‖zm + (ρ : ℂ) * ζ‖ ≤ ‖zm‖ + ‖(ρ : ℂ) * ζ‖ := norm_add_le _ _
          _ = ‖zm‖ + ρ * ‖ζ‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
          _ ≤ ‖zm‖ + ρ * 1 := by gcongr
          _ ≤ 1 := by dsimp [ρ]; linarith
      have hmemK : γ (zm + (ρ : ℂ) * ζ) ∈ K :=
        ⟨zm + (ρ : ℂ) * ζ, by simpa [Metric.mem_closedBall, dist_zero_right] using harg, rfl⟩
      show F (cToCn1 zm + ζ • cToCn1 ρ) ∈ Uε
      have hpt : F (cToCn1 zm + ζ • cToCn1 ρ) = γ (zm + (ρ : ℂ) * ζ) := by
        dsimp [F]
        rw [← cToCn1_smul, ← cToCn1_add, mul_comm ζ (ρ : ℂ), cn1Proj0L_cToCn1]
      rw [hpt]
      exact Metric.self_subset_thickening hε_pos K hmemK
    have havg_u : uε (γ zm) ≤ (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          uε (γ (zm + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
      have hsub := hF_psh.2 (cToCn1 zm) (cToCn1 ρ) hdisc
      have heq0 : (uε ∘ F) (cToCn1 zm) = uε (γ zm) := by simp [F]
      have heq_th : ∀ θ : ℝ,
          (uε ∘ F) (cToCn1 zm + Complex.exp ((θ : ℂ) * Complex.I) • cToCn1 ρ) =
            uε (γ (zm + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
        intro θ
        simp only [Function.comp_def]
        rw [← cToCn1_smul, ← cToCn1_add, mul_comm (Complex.exp _) (ρ : ℂ)]
        rfl
      rw [heq0] at hsub
      simpa only [heq_th] using hsub
    have havg_sq : η * ‖zm‖ ^ 2 < (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          η * ‖zm + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul, mul_left_comm, integral_norm_add_exp_sq zm ρ]
      nlinarith [sq_pos_of_pos hρ_pos]
    have hcirc_cont : Continuous fun θ : ℝ => zm + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      fun_prop
    have hint_u : IntervalIntegrable
        (fun θ : ℝ => uε (γ (zm + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))
        volume 0 (2 * Real.pi) :=
      (huε_cd.continuous.comp (hγ.continuous.comp hcirc_cont)).intervalIntegrable _ _
    have hint_sq : IntervalIntegrable
        (fun θ : ℝ => η * ‖zm + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2)
        volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hlt_h : hfun zm < (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          hfun (zm + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      calc hfun zm = uε (γ zm) + η * ‖zm‖ ^ 2 := rfl
        _ < ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              uε (γ (zm + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) +
            ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              η * ‖zm + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2) :=
            add_lt_add_of_le_of_lt havg_u havg_sq
        _ = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              hfun (zm + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
            rw [← mul_add, ← intervalIntegral.integral_add hint_u hint_sq]
    have hle_pt : ∀ θ : ℝ, hfun (zm + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤ hfun zm := by
      intro θ
      apply hzm_max
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖zm + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖
          ≤ ‖zm‖ + ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := norm_add_le _ _
        _ = ‖zm‖ + ρ * 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
              Complex.norm_exp_ofReal_mul_I]
        _ ≤ 1 := by dsimp [ρ]; linarith
    have hint_h : IntervalIntegrable
        (fun θ : ℝ => hfun (zm + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        volume 0 (2 * Real.pi) :=
      ((hh_cont.comp hcirc_cont)).intervalIntegrable _ _
    have hle_avg : (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          hfun (zm + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤ hfun zm := by
      have hi := intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_h
        intervalIntegrable_const (fun θ _ => hle_pt θ)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
      calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              hfun (zm + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * hfun zm) :=
            mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr Real.two_pi_pos.le)
        _ = hfun zm := by field_simp [Real.two_pi_pos.ne']
    linarith
  have hζ₀_ball : ζ₀ ∈ Metric.closedBall (0 : ℂ) 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hζ₀
  have hh_le : hfun ζ₀ ≤ hfun zm := hzm_max hζ₀_ball
  have hzm_sph : zm ∈ Metric.sphere (0 : ℂ) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hzm_norm
  have h_u_zm_le : u (γ zm) ≤ u (γ ζ₁) := hζ₁_max hzm_sph
  have h_err0 : |uε (γ ζ₀) - u (γ ζ₀)| ≤ η :=
    huε_close (γ ζ₀) ⟨ζ₀, hζ₀_ball, rfl⟩
  have h_errm : |uε (γ zm) - u (γ zm)| ≤ η :=
    huε_close (γ zm) ⟨zm, hzm_ball, rfl⟩
  have h_sq0 : 0 ≤ η * ‖ζ₀‖ ^ 2 := by positivity
  have h_sqm : η * ‖zm‖ ^ 2 = η := by rw [hzm_norm, one_pow, mul_one]
  dsimp only [hfun] at hh_le
  rw [h_sqm] at hh_le
  have h1 : u (γ ζ₀) ≤ uε (γ ζ₀) + η := by linarith [(abs_le.mp h_err0).1]
  have h2 : uε (γ zm) ≤ u (γ zm) + η := by linarith [(abs_le.mp h_errm).2]
  have h_eps : 3 * η = ε' := by dsimp [η]; ring
  linarith

private lemma mem_of_Icc_clopen {U S : Set ℝ} (hU : IsOpen U) (hS : IsClosed S)
    (h0 : (0 : ℝ) ∈ U) (hiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ U ↔ t ∈ S) :
    (1 : ℝ) ∈ U := by
  let U₁ : Set (Set.Icc (0 : ℝ) 1) := Subtype.val ⁻¹' U
  let U₂ : Set (Set.Icc (0 : ℝ) 1) := (Subtype.val ⁻¹' S)ᶜ
  have hU₁ : IsOpen U₁ := hU.preimage continuous_subtype_val
  have hU₂ : IsOpen U₂ := (hS.preimage continuous_subtype_val).isOpen_compl
  have hdisj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_iff]
    intro ⟨t, ht⟩ ⟨ht₁, ht₂⟩
    exact ht₂ ((hiff t ht).mp ht₁)
  have huniv : (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ⊆ U₁ ∪ U₂ := by
    intro ⟨t, ht⟩ _
    by_cases h : t ∈ U
    · exact Or.inl h
    · exact Or.inr fun hSt => h ((hiff t ht).mpr hSt)
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hsub_univ := isPreconnected_univ.subset_left_of_subset_union hU₁ hU₂ hdisj huniv
    ⟨⟨0, by simp⟩, Set.mem_univ _, h0⟩
  exact hsub_univ (Set.mem_univ ⟨1, by simp⟩)

/-- Continuity method (Kontinuitätssatz) along polynomial sub-barriers for a pseudoconvex open
set `Ω ⊆ ℂⁿ`. -/
private theorem negLogBdist_le_re_poly_of_isPseudoconvex {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hpc : IsPseudoconvex Ω) (hne_fr : (frontier Ω).Nonempty)
    {a b : Cn n} (hab : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → a + ζ • b ∈ Ω)
    (P : Polynomial ℂ)
    (hP : ∀ ζ : ℂ, ‖ζ‖ = 1 → -Real.log (bdist Ω (a + ζ • b)) ≤ (P.eval ζ).re) :
    -Real.log (bdist Ω a) ≤ (P.eval 0).re := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨_, u, hu_psh, hu_comp⟩ := hpc
  let r : ℝ := Real.exp (-((P.eval 0).re + δ))
  have hr_pos : 0 < r := Real.exp_pos _
  have hball_sub : Metric.ball a r ⊆ Ω := by
    intro y hy
    let c₀ : ℂ := Complex.exp (-(P.eval 0 + (δ : ℂ)))
    have hc₀_norm : ‖c₀‖ = r := by
      dsimp [c₀, r]
      rw [Complex.norm_exp]
      simp
    have hc₀_ne : c₀ ≠ 0 := Complex.exp_ne_zero _
    let w : Cn n := c₀⁻¹ • (y - a)
    have hw_lt : ‖w‖ < 1 := by
      dsimp [w]
      rw [norm_smul, norm_inv, hc₀_norm]
      have hy_dist : ‖y - a‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      exact (inv_mul_lt_one₀ hr_pos).mpr hy_dist
    have hw_le : ‖w‖ ≤ 1 := hw_lt.le
    let Φ : ℝ × ℂ → Cn n := fun p =>
      a + p.2 • b + ((p.1 : ℂ) * Complex.exp (-(P.eval p.2 + (δ : ℂ)))) • w
    have hΦ_cont : Continuous Φ := by
      refine (continuous_const.add (continuous_snd.smul continuous_const)).add ?_
      have hc1 : Continuous fun p : ℝ × ℂ => (p.1 : ℂ) * Complex.exp (-(P.eval p.2 + (δ : ℂ))) :=
        (Complex.continuous_ofReal.comp continuous_fst).mul
          (Complex.continuous_exp.comp ((P.continuous.comp continuous_snd).add continuous_const).neg)
      exact hc1.smul continuous_const
    have hΦ_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ζ : ℂ, ‖ζ‖ = 1 → Φ (t, ζ) ∈ Ω := by
      intro t ht ζ hζ
      have hζ_mem : a + ζ • b ∈ Ω := hab ζ hζ.le
      have hbd_pos : 0 < bdist Ω (a + ζ • b) := bdist_pos_of_mem_open hΩ hne_fr hζ_mem
      have hPζ := hP ζ hζ
      have hexp_le : Real.exp (-(P.eval ζ).re) ≤ bdist Ω (a + ζ • b) := by
        rw [← Real.log_le_log_iff (Real.exp_pos _) hbd_pos, Real.log_exp]
        linarith
      have hdist_lt : dist (Φ (t, ζ)) (a + ζ • b) < bdist Ω (a + ζ • b) := by
        dsimp [Φ]
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1, Complex.norm_exp]
        have hre : (-(P.eval ζ + (δ : ℂ))).re = -(P.eval ζ).re - δ := by
          simp; ring
        rw [hre, Real.exp_sub]
        have h2 : Real.exp (-(P.eval ζ).re) / Real.exp δ < Real.exp (-(P.eval ζ).re) :=
          div_lt_self (Real.exp_pos _) (Real.one_lt_exp_iff.mpr hδ)
        calc t * (Real.exp (-(P.eval ζ).re) / Real.exp δ) * ‖w‖
            ≤ 1 * (Real.exp (-(P.eval ζ).re) / Real.exp δ) * 1 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right ht.2 (by positivity)) hw_le
                (norm_nonneg _) (by positivity)
          _ = Real.exp (-(P.eval ζ).re) / Real.exp δ := by ring
          _ < Real.exp (-(P.eval ζ).re) := h2
          _ ≤ bdist Ω (a + ζ • b) := hexp_le
      exact ball_bdist_subset hζ_mem hdist_lt
    let Kbd : Set (Cn n) := Φ '' (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1)
    have hKbd_comp : IsCompact Kbd :=
      (isCompact_Icc.prod (isCompact_sphere (0 : ℂ) 1)).image hΦ_cont
    have hKbd_sub : Kbd ⊆ Ω := by
      rintro z ⟨⟨t, ζ⟩, ⟨ht, hζ⟩, rfl⟩
      exact hΦ_bd t ht ζ (by simpa [Metric.mem_sphere, dist_zero_right] using hζ)
    have hKbd_ne : Kbd.Nonempty := ⟨Φ (0, 1), ⟨(0, 1), ⟨by simp, by simp⟩, rfl⟩⟩
    obtain ⟨z_max, _, hM⟩ := hKbd_comp.exists_isMaxOn hKbd_ne (hu_psh.1.mono hKbd_sub)
    let M : ℝ := u z_max
    let KM : Set (Cn n) := {z : Cn n | z ∈ Ω ∧ u z ≤ M}
    have hKM_comp : IsCompact KM := hu_comp M
    have hKM_closed : IsClosed KM := hKM_comp.isClosed
    let Uopen : Set ℝ := {t : ℝ | ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → Φ (t, ζ) ∈ Ω}
    have hUopen : IsOpen Uopen := by
      rw [isOpen_iff_mem_nhds]
      intro t₀ ht₀
      have hsub : ({t₀} ×ˢ Metric.closedBall (0 : ℂ) 1) ⊆ Φ ⁻¹' Ω := by
        rintro ⟨t, ζ⟩ ⟨ht, hζ⟩
        rcases Set.mem_singleton_iff.mp ht with rfl
        exact ht₀ ζ (by simpa [Metric.mem_closedBall, dist_zero_right] using hζ)
      obtain ⟨W₁, W₂, hW₁, _, ht₀W, hW₂c, hprod⟩ :=
        generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℂ) 1)
          (hΩ.preimage hΦ_cont) hsub
      exact Filter.mem_of_superset (hW₁.mem_nhds (ht₀W rfl)) fun t ht ζ hζ =>
        hprod ⟨ht, hW₂c (by simpa [Metric.mem_closedBall, dist_zero_right] using hζ)⟩
    let Sclosed : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → Φ (t, ζ) ∈ KM}
    have hSclosed : IsClosed Sclosed := by
      have heq : Sclosed = Set.Icc (0 : ℝ) 1 ∩
          ⋂ (ζ : ℂ) (_ : ‖ζ‖ ≤ 1), (fun t : ℝ => Φ (t, ζ)) ⁻¹' KM := by
        ext t
        simp [Sclosed]
      rw [heq]
      refine isClosed_Icc.inter (isClosed_iInter fun ζ => isClosed_iInter fun _ => ?_)
      exact hKM_closed.preimage (hΦ_cont.comp (continuous_id.prodMk continuous_const))
    have hIcc_iff : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ Uopen ↔ t ∈ Sclosed := by
      intro t ht
      refine ⟨fun ht_open => ⟨ht, fun ζ hζ => ⟨ht_open ζ hζ, ?_⟩⟩, fun hS ζ hζ => (hS.2 ζ hζ).1⟩
      let γ : ℂ → Cn n := fun z => Φ (t, z)
      have hγ_diff : Differentiable ℂ γ := by
        dsimp [γ, Φ]
        refine (differentiable_const _).add (differentiable_id.smul_const b) |>.add ?_
        exact (((differentiable_const _).mul ((P.differentiable.add (differentiable_const _)).neg.cexp)).smul_const w)
      obtain ⟨ζ₁, hζ₁_norm, hmax⟩ := isContinuousPSH_max_holomorphic hΩ hu_psh hγ_diff ht_open hζ
      have hmem_Kbd : γ ζ₁ ∈ Kbd :=
        ⟨(t, ζ₁), ⟨ht, by simpa [Metric.mem_sphere, dist_zero_right] using hζ₁_norm⟩, rfl⟩
      exact hmax.trans (hM hmem_Kbd)
    have h0_mem : (0 : ℝ) ∈ Uopen := by
      intro ζ hζ
      simpa [Uopen, Φ] using hab ζ hζ
    have h1_mem : (1 : ℝ) ∈ Uopen := mem_of_Icc_clopen hUopen hSclosed h0_mem hIcc_iff
    have hy_eq : Φ (1, 0) = y := by
      dsimp [Φ, w, c₀]
      rw [zero_smul, add_zero, one_mul, smul_smul, mul_inv_cancel₀ hc₀_ne, one_smul, add_sub_cancel]
    rw [← hy_eq]
    exact h1_mem 0 (by simp)
  have hr_le : r ≤ bdist Ω a := by
    refine (Metric.le_infDist hne_fr).mpr fun q hq => ?_
    by_contra hlt
    push Not at hlt
    have hq_mem : q ∈ Ω := hball_sub (by simpa [Metric.mem_ball, dist_comm] using hlt)
    rw [hΩ.frontier_eq] at hq
    exact hq.2 hq_mem
  have hbd_a_pos : 0 < bdist Ω a := lt_of_lt_of_le hr_pos hr_le
  rw [← Real.log_le_log_iff hr_pos hbd_a_pos] at hr_le
  dsimp [r] at hr_le
  rw [Real.log_exp] at hr_le
  linarith

private lemma negLogBdist_circleAverage_le {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (hpc : IsPseudoconvex Ω) (hne_fr : (frontier Ω).Nonempty)
    {a b : Cn n} (hab : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → a + ζ • b ∈ Ω) :
    -Real.log (bdist Ω a) ≤
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          -Real.log (bdist Ω (a + Complex.exp ((θ : ℂ) * Complex.I) • b)) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let T : ℝ := 2 * Real.pi
  have : Fact (0 < T) := ⟨Real.two_pi_pos⟩
  let g : ℝ → ℝ := fun θ =>
    -Real.log (bdist Ω (a + Complex.exp ((θ : ℂ) * Complex.I) • b))
  have hg_cont : Continuous g := by
    rw [← continuousOn_univ]
    exact (negLogBdist_continuousOn hΩ hne_fr).comp
      (by fun_prop : Continuous fun θ : ℝ => a + Complex.exp ((θ : ℂ) * Complex.I) • b).continuousOn
      fun θ _ => hab _ (by rw [Complex.norm_exp_ofReal_mul_I])
  have hg_per : Function.Periodic (fun θ : ℝ => (g θ : ℂ)) T := by
    intro θ
    have hexp : Complex.exp (((θ + T : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      push_cast [T]
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact congrArg (fun z : ℂ => ((-Real.log (bdist Ω (a + z • b)) : ℝ) : ℂ)) hexp
  let G : C(AddCircle T, ℂ) :=
    ⟨hg_per.lift, continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp hg_cont)⟩
  have hG_mem : G ∈ ((Submodule.span ℂ (Set.range (@fourier T))).topologicalClosure :
      Set C(AddCircle T, ℂ)) := by
    rw [span_fourier_closure_eq_top]
    trivial
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hG_mem
  obtain ⟨Φ₀, hΦ₀_span, hΦ₀_dist⟩ := hG_mem (ε / 2) (half_pos hε)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hΦ₀_span
  let P₀ : Polynomial ℂ := ∑ k ∈ c.support,
    if (0 : ℤ) ≤ k then Polynomial.C (c k) * Polynomial.X ^ k.natAbs
    else Polynomial.C (star (c k)) * Polynomial.X ^ k.natAbs
  let Q : Polynomial ℂ := P₀ + Polynomial.C ((ε / 2 : ℝ) : ℂ)
  have hfourier_eval : ∀ (k : ℤ) (θ : ℝ),
      fourier k (θ : AddCircle T) =
        if (0 : ℤ) ≤ k then Complex.exp ((θ : ℂ) * Complex.I) ^ k.natAbs
        else star (Complex.exp ((θ : ℂ) * Complex.I) ^ k.natAbs) := by
    intro k θ
    have hcoeff : ∀ m : ℕ, fourier (m : ℤ) (θ : AddCircle T) =
        Complex.exp ((θ : ℂ) * Complex.I) ^ m := by
      intro m
      rw [fourier_coe_apply]
      have harg : 2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (θ : ℂ) / (T : ℂ) =
          (m : ℂ) * ((θ : ℂ) * Complex.I) := by
        dsimp [T]
        push_cast
        field_simp [Real.two_pi_pos.ne']
      rw [harg, Complex.exp_nat_mul]
    split_ifs with hk
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      simpa using hcoeff m
    · have hkm : k = -((k.natAbs : ℕ) : ℤ) := by omega
      nth_rw 1 [hkm]
      rw [fourier_neg, hcoeff k.natAbs]
      rfl
  have hfour_cont : ∀ k : ℤ, Continuous fun θ : ℝ => fourier k (θ : AddCircle T) := by
    intro k
    have heq : (fun θ : ℝ => fourier k (θ : AddCircle T)) =
        fun θ : ℝ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ) / (T : ℂ)) := by
      funext θ; exact fourier_coe_apply
    rw [heq]
    fun_prop
  have hP₀_eq : ∀ θ : ℝ,
      (P₀.eval (Complex.exp ((θ : ℂ) * Complex.I))).re =
        ((c.sum fun k ck => ck • fourier k) (θ : AddCircle T)).re := by
    intro θ
    dsimp only [P₀]
    rw [Polynomial.eval_finsetSum, Complex.re_sum, Finsupp.sum]
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hfourier_eval k θ]
    split_ifs with hk
    · simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    · have h1 : ((Polynomial.C (star (c k)) * Polynomial.X ^ k.natAbs).eval
          (Complex.exp ((θ : ℂ) * Complex.I))).re =
          (star (c k) * Complex.exp ((θ : ℂ) * Complex.I) ^ k.natAbs).re := by
        simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [h1, ← Complex.conj_re]
      congr 1
      simp [mul_comm]
  have hQ_bd : ∀ ζ : ℂ, ‖ζ‖ = 1 → -Real.log (bdist Ω (a + ζ • b)) ≤ (Q.eval ζ).re := by
    intro ζ hζ
    let θ : ℝ := Complex.arg ζ
    have hζ_eq : Complex.exp ((θ : ℂ) * Complex.I) = ζ := by
      have h := Complex.norm_mul_exp_arg_mul_I ζ
      rw [hζ, Complex.ofReal_one, one_mul] at h
      exact h
    have hdist_pt : |(g θ) - ((c.sum fun k ck => ck • fourier k) (θ : AddCircle T)).re| <
        ε / 2 := by
      have hre : ((G (θ : AddCircle T) - (c.sum fun k ck => ck • fourier k)
          (θ : AddCircle T)).re) =
          g θ - ((c.sum fun k ck => ck • fourier k) (θ : AddCircle T)).re := by
        simp [G, Function.Periodic.lift_coe]
      rw [← hre]
      calc |((G (θ : AddCircle T) - (c.sum fun k ck => ck • fourier k)
            (θ : AddCircle T)).re)|
          ≤ ‖G (θ : AddCircle T) - (c.sum fun k ck => ck • fourier k)
            (θ : AddCircle T)‖ := Complex.abs_re_le_norm _
        _ = dist (G (θ : AddCircle T)) ((c.sum fun k ck => ck • fourier k)
            (θ : AddCircle T)) := (dist_eq_norm _ _).symm
        _ ≤ dist G (c.sum fun k ck => ck • fourier k) :=
            ContinuousMap.dist_apply_le_dist (θ : AddCircle T)
        _ < ε / 2 := hΦ₀_dist
    have hQ_re : (Q.eval ζ).re =
        ((c.sum fun k ck => ck • fourier k) (θ : AddCircle T)).re + ε / 2 := by
      dsimp [Q]
      rw [Polynomial.eval_add, Polynomial.eval_C, Complex.add_re, Complex.ofReal_re, ← hζ_eq,
        hP₀_eq θ]
    have hg_eq : -Real.log (bdist Ω (a + ζ • b)) = g θ := by
      dsimp [g]; rw [hζ_eq]
    rw [hg_eq, hQ_re]
    linarith [(abs_lt.mp hdist_pt).2]
  have h0_le := negLogBdist_le_re_poly_of_isPseudoconvex hΩ hpc hne_fr hab Q hQ_bd
  have hQ0 : (Q.eval 0).re = (P₀.eval 0).re + ε / 2 := by
    dsimp [Q]; simp
  have hP₀_0 : (P₀.eval 0).re = ∑ k ∈ c.support, if k = 0 then (c k).re else 0 := by
    dsimp only [P₀]
    rw [Polynomial.eval_finsetSum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hna : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk0
      split_ifs <;> simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, zero_pow hna]
  have hΦ_int : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((c.sum fun k ck => ck • fourier k) (θ : AddCircle T)).re = (P₀.eval 0).re := by
    rw [hP₀_0]
    have hsum_eq : ∀ θ : ℝ,
        ((c.sum fun k ck => ck • fourier k) (θ : AddCircle T)).re =
          ∑ k ∈ c.support, (c k * fourier k (θ : AddCircle T)).re := by
      intro θ
      rw [Finsupp.sum]
      simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Complex.re_sum]
    simp_rw [hsum_eq]
    have hint_k : ∀ k ∈ c.support, IntervalIntegrable
        (fun θ : ℝ => (c k * fourier k (θ : AddCircle T)).re) volume 0 (2 * Real.pi) :=
      fun k _ => Continuous.intervalIntegrable
        (Complex.continuous_re.comp (continuous_const.mul (hfour_cont k))) _ _
    rw [intervalIntegral.integral_finsetSum hint_k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk0 : k = 0
    · subst hk0
      simp only [ite_true]
      have hf0 : ∀ θ : ℝ, fourier (0 : ℤ) (θ : AddCircle T) = 1 := by
        intro θ
        rw [fourier_coe_apply]
        simp
      simp_rw [hf0, mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [Real.two_pi_pos.ne']
    · simp only [hk0, ite_false]
      have hna : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk0
      have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (c k * fourier k (θ : AddCircle T)).re = 0 := by
        have hfn_eq : (fun θ : ℝ => (c k * fourier k (θ : AddCircle T)).re) =
            fun θ : ℝ => ((if (0 : ℤ) ≤ k then c k else star (c k)) *
              Complex.exp ((θ : ℂ) * Complex.I) ^ k.natAbs).re := by
          funext θ
          rw [hfourier_eval k θ]
          split_ifs
          · rfl
          · rw [← Complex.conj_re]
            congr 1
            simp [mul_comm]
        rw [hfn_eq]
        exact CConvexGromov.Standard.Mkh.integral_re_mul_exp_pow _ k.natAbs hna
      rw [hint0, mul_zero]
  have hΦ_le_g : ∀ θ : ℝ,
      ((c.sum fun k ck => ck • fourier k) (θ : AddCircle T)).re ≤ g θ + ε / 2 := by
    intro θ
    have hre : ((G (θ : AddCircle T) - (c.sum fun k ck => ck • fourier k)
        (θ : AddCircle T)).re) =
        g θ - ((c.sum fun k ck => ck • fourier k) (θ : AddCircle T)).re := by
      simp [G, Function.Periodic.lift_coe]
    have hdist_pt : |g θ - ((c.sum fun k ck => ck • fourier k) (θ : AddCircle T)).re| <
        ε / 2 := by
      rw [← hre]
      calc |((G (θ : AddCircle T) - (c.sum fun k ck => ck • fourier k)
            (θ : AddCircle T)).re)|
          ≤ ‖G (θ : AddCircle T) - (c.sum fun k ck => ck • fourier k)
            (θ : AddCircle T)‖ := Complex.abs_re_le_norm _
        _ = dist (G (θ : AddCircle T)) ((c.sum fun k ck => ck • fourier k)
            (θ : AddCircle T)) := (dist_eq_norm _ _).symm
        _ ≤ dist G (c.sum fun k ck => ck • fourier k) :=
            ContinuousMap.dist_apply_le_dist (θ : AddCircle T)
        _ < ε / 2 := hΦ₀_dist
    linarith [(abs_lt.mp hdist_pt).1]
  have hint_Φ : IntervalIntegrable
      (fun θ : ℝ => ((c.sum fun k ck => ck • fourier k) (θ : AddCircle T)).re)
      volume 0 (2 * Real.pi) := by
    have hcont_Φ : Continuous fun θ : ℝ =>
        ((c.sum fun k ck => ck • fourier k) (θ : AddCircle T)).re := by
      have heq : (fun θ : ℝ => ((c.sum fun k ck => ck • fourier k) (θ : AddCircle T)).re) =
          fun θ : ℝ => ∑ k ∈ c.support, (c k * fourier k (θ : AddCircle T)).re := by
        funext θ
        rw [Finsupp.sum]
        simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Complex.re_sum]
      rw [heq]
      exact continuous_finsetSum _ fun k _ =>
        Complex.continuous_re.comp (continuous_const.mul (hfour_cont k))
    exact hcont_Φ.intervalIntegrable _ _
  have hint_g : IntervalIntegrable (fun θ : ℝ => g θ + ε / 2) volume 0 (2 * Real.pi) :=
    (hg_cont.add continuous_const).intervalIntegrable _ _
  have hint_g0 : IntervalIntegrable g volume 0 (2 * Real.pi) :=
    hg_cont.intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_Φ hint_g
    (fun θ _ => hΦ_le_g θ)
  rw [intervalIntegral.integral_add hint_g0 intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  have havg_le : (P₀.eval 0).re ≤
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) + ε / 2 := by
    rw [← hΦ_int]
    calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((c.sum fun k ck => ck • fourier k) (θ : AddCircle T)).re
        ≤ (2 * Real.pi)⁻¹ * ((∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) + 2 * Real.pi * (ε / 2)) :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) + ε / 2 := by
          field_simp [Real.two_pi_pos.ne']
  dsimp only [g] at havg_le
  linarith

/-- **Part (b) of `found:levi-pseudoconvex-domain` (logarithmic distance-to-boundary characterization,
Hörmander Theorem 2.6.7):**
For a bounded open set `Ω ⊆ ℂⁿ`, `z ↦ -log (bdist Ω z)` is continuous plurisubharmonic on `Ω` iff
`Ω` is pseudoconvex (`IsPseudoconvex Ω`). -/
theorem negLogBdist_isContinuousPSH_iff_isPseudoconvex {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) :
    IsContinuousPSH Ω (fun z => -Real.log (bdist Ω z)) ↔ IsPseudoconvex Ω := by
  by_cases hne : Ω.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    refine ⟨fun _ => isPseudoconvex_empty, fun _ => ?_⟩
    refine ⟨continuousOn_empty _, fun a b hab => ?_⟩
    exfalso
    exact hab 0 (by simp)
  by_cases hn : 1 ≤ n
  swap
  · have hn0 : n = 0 := by omega
    subst hn0
    have hconst : (fun z : Cn 0 => -Real.log (bdist Ω z)) = fun _ => (0 : ℝ) := by
      funext z
      have hfr_empty : frontier Ω = ∅ := by
        have : Ω = Set.univ := Set.eq_univ_iff_forall.mpr fun w => by
          obtain ⟨y, hy⟩ := hne
          rwa [Subsingleton.elim w y]
        rw [this, frontier_univ]
      rw [bdist, hfr_empty]
      simp
    rw [hconst]
    exact ⟨fun h => ⟨hΩ, fun _ => 0, h, fun _ => (Set.toFinite _).isCompact⟩,
      fun _ => isContinuousPSH_const Ω 0⟩
  have hne_fr : (frontier Ω).Nonempty := frontier_nonempty_of_bounded_nonempty hn hb hne
  constructor
  · intro hpsh
    refine ⟨hΩ, fun z => -Real.log (bdist Ω z), hpsh, fun c => ?_⟩
    let δc : ℝ := Real.exp (-c)
    have hδc_pos : 0 < δc := Real.exp_pos _
    have heq : {z : Cn n | z ∈ Ω ∧ -Real.log (bdist Ω z) ≤ c} =
        {z : Cn n | z ∈ closure Ω ∧ δc ≤ bdist Ω z} := by
      ext z
      constructor
      · rintro ⟨hzΩ, hle⟩
        have hpos := bdist_pos_of_mem_open hΩ hne_fr hzΩ
        refine ⟨subset_closure hzΩ, ?_⟩
        rw [← Real.log_le_log_iff hδc_pos hpos]
        dsimp [δc]
        rw [Real.log_exp]
        linarith
      · rintro ⟨hz_cl, hge⟩
        have hpos : 0 < bdist Ω z := lt_of_lt_of_le hδc_pos hge
        have hz_nfr : z ∉ frontier Ω := fun hfr => by
          have hzero : bdist Ω z = 0 := (isClosed_frontier.mem_iff_infDist_zero hne_fr).mp hfr
          linarith
        have hzΩ : z ∈ Ω := by
          rw [hΩ.frontier_eq] at hz_nfr
          exact by_contra fun hnot => hz_nfr ⟨hz_cl, hnot⟩
        refine ⟨hzΩ, ?_⟩
        rw [← Real.log_le_log_iff hδc_pos hpos] at hge
        dsimp [δc] at hge
        rw [Real.log_exp] at hge
        linarith
    rw [heq]
    have hcl_c : IsCompact (closure Ω) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
    have hclosed : IsClosed {z : Cn n | z ∈ closure Ω ∧ δc ≤ bdist Ω z} :=
      isClosed_closure.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
    exact hcl_c.of_isClosed_subset hclosed (fun _ hx => hx.1)
  · intro hpc
    refine ⟨negLogBdist_continuousOn hΩ hne_fr, fun a b hab => ?_⟩
    exact negLogBdist_circleAverage_le hΩ hpc hne_fr hab

end NegLogBdist

section Summary

variable {n : ℕ}

/-- **Part (a) of `found:levi-pseudoconvex-domain`:**
Levi pseudoconvexity at `p ∈ frontier Ω` is independent of the choice of `C²` local defining
function. -/
theorem localDefining_leviPscAt_iff_of_isLocalDefining {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {p : Cn n} (hp : p ∈ frontier Ω) {ρ₁ ρ₂ : Cn n → ℝ}
    (h₁ : IsLocalDefiningFunction 2 Ω p ρ₁) (h₂ : IsLocalDefiningFunction 2 Ω p ρ₂) :
    LeviPscAt ρ₁ p ↔ LeviPscAt ρ₂ p := by
  obtain ⟨c, hc, _, htan, hlevi_eq⟩ :=
    leviFormVec_eq_pos_smul_of_localDefining hΩ hp h₁ h₂
  rw [leviPscAt_iff_leviFormVec, leviPscAt_iff_leviFormVec]
  constructor
  · intro h v hv
    have hv₁ : dFormReal ρ₁ p v = 0 := by
      have hv₂ : v ∈ holTangent ρ₂ p := (mem_holTangent ρ₂ p v).mpr (by simpa [dAt_cplx_eq_dFormReal] using hv)
      rw [htan, mem_holTangent, dAt_cplx_eq_dFormReal] at hv₂
      exact hv₂
    have hv₁_tan : v ∈ holTangent ρ₁ p := (mem_holTangent ρ₁ p v).mpr (by simpa [dAt_cplx_eq_dFormReal] using hv₁)
    rw [hlevi_eq v hv₁_tan]
    exact mul_nonneg hc.le (h v hv₁)
  · intro h v hv
    have hv₁_tan : v ∈ holTangent ρ₁ p := (mem_holTangent ρ₁ p v).mpr (by simpa [dAt_cplx_eq_dFormReal] using hv)
    have hv₂ : dFormReal ρ₂ p v = 0 := by
      have := hv₁_tan
      rw [← htan, mem_holTangent, dAt_cplx_eq_dFormReal] at this
      exact this
    have hm : 0 ≤ c * leviFormVec ρ₁ p v := by
      rw [← hlevi_eq v hv₁_tan]
      exact h v hv₂
    exact nonneg_of_mul_nonneg_right hm hc

/-- Existential vs. universal local-defining-function Levi pseudoconvexity at `p ∈ frontier Ω`
under `HasCkBoundary 2 Ω`. -/
theorem localDefining_exists_iff_forall {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (hCk : HasCkBoundary 2 Ω) {p : Cn n} (hp : p ∈ frontier Ω) :
    (∃ ρ : Cn n → ℝ, IsLocalDefiningFunction 2 Ω p ρ ∧ LeviPscAt ρ p) ↔
      (∀ ρ : Cn n → ℝ, IsLocalDefiningFunction 2 Ω p ρ → LeviPscAt ρ p) := by
  constructor
  · rintro ⟨ρ₁, h₁, hpsc₁⟩ ρ₂ h₂
    exact (localDefining_leviPscAt_iff_of_isLocalDefining hΩ hp h₁ h₂).mp hpsc₁
  · intro hall
    obtain ⟨ρ, hρ⟩ := hCk p hp
    exact ⟨ρ, hρ, hall ρ hρ⟩

/-- **Part (b) of `found:levi-pseudoconvex-domain`:**
For a bounded open set `Ω ⊆ ℂⁿ` with `C²` boundary (`HasCkBoundary 2 Ω`), pseudoconvexity
(`IsPseudoconvex Ω`) is equivalent to Levi pseudoconvexity (`IsLeviPseudoconvex Ω`). -/
theorem isPseudoconvex_iff_isLeviPseudoconvex {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hCk : HasCkBoundary 2 Ω) :
    IsPseudoconvex Ω ↔ IsLeviPseudoconvex Ω :=
  ⟨fun hpc => isLeviPseudoconvex_of_isPseudoconvex hΩ hpc,
    fun hlevi => isPseudoconvex_of_isLeviPseudoconvex hΩ hb hCk hlevi⟩

/-- **Part (b) of `found:levi-pseudoconvex-domain`:**
For a bounded open set `Ω ⊆ ℂⁿ` with `C²` boundary, `-log (bdist Ω ·)` is continuous
plurisubharmonic on `Ω` iff `Ω` is Levi pseudoconvex. -/
theorem negLogBdist_isContinuousPSH_iff_isLeviPseudoconvex {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hCk : HasCkBoundary 2 Ω) :
    IsContinuousPSH Ω (fun z => -Real.log (bdist Ω z)) ↔ IsLeviPseudoconvex Ω :=
  (negLogBdist_isContinuousPSH_iff_isPseudoconvex hΩ hb).trans
    (isPseudoconvex_iff_isLeviPseudoconvex hΩ hb hCk)

/-- Invariance of `IsLeviPseudoconvex` under continuous `ℂ`-linear equivalences (such as coordinate
permutations and unitary changes of variables). -/
theorem isLeviPseudoconvex_preimage_linearEquiv {Ω : Set (Cn n)} (e : Cn n ≃L[ℂ] Cn n)
    (hlevi : IsLeviPseudoconvex Ω) :
    IsLeviPseudoconvex (e ⁻¹' Ω) := by
  intro p hp ρ hρ
  have hep_fr : e p ∈ frontier Ω := by
    have hp' : p ∈ frontier (e.toHomeomorph ⁻¹' Ω) := hp
    rw [← e.toHomeomorph.preimage_frontier Ω] at hp'
    exact hp'
  rcases hρ with ⟨U, hU, hcd, hiff, hne⟩
  let eR : Cn n →L[ℝ] Cn n := e.symm.toContinuousLinearMap.restrictScalars ℝ
  let ρ₀ : Cn n → ℝ := ρ ∘ eR
  have heR_ep : eR (e p) = p := e.symm_apply_apply p
  let V : Set (Cn n) := eR ⁻¹' U
  have hV_nhds : V ∈ 𝓝 (e p) :=
    eR.continuous.continuousAt.preimage_mem_nhds (by simpa [heR_ep] using hU)
  have hcd₀ : ContDiffOn ℝ 2 ρ₀ V := hcd.comp eR.contDiff.contDiffOn fun _ hx => hx
  have hiff₀ : ∀ x ∈ V, x ∈ Ω ↔ ρ₀ x < 0 := by
    intro x hx
    have hx' : eR x ∈ e ⁻¹' Ω ↔ ρ₀ x < 0 := hiff (eR x) hx
    have hx_mem : eR x ∈ e ⁻¹' Ω ↔ x ∈ Ω := by
      show e (eR x) ∈ Ω ↔ x ∈ Ω
      rw [show e (eR x) = x from e.apply_symm_apply x]
    exact hx_mem.symm.trans hx'
  have hev_fd : fderiv ℝ ρ₀ =ᶠ[𝓝 (e p)] fun y => (fderiv ℝ ρ (eR y)).comp eR := by
    obtain ⟨W, hWU, hW_open, hpW⟩ := mem_nhds_iff.mp hU
    have hV₀_open : IsOpen (eR ⁻¹' W) := hW_open.preimage eR.continuous
    have hepW : e p ∈ eR ⁻¹' W := by simpa [heR_ep] using hpW
    filter_upwards [hV₀_open.mem_nhds hepW] with y hy
    have hdiff_ρ : DifferentiableAt ℝ ρ (eR y) :=
      ((hcd.mono hWU).contDiffAt (hW_open.mem_nhds hy)).differentiableAt (by norm_num)
    exact (hdiff_ρ.hasFDerivAt.comp y eR.hasFDerivAt).fderiv
  have hne₀ : fderiv ℝ ρ₀ (e p) ≠ 0 := by
    rw [hev_fd.eq_of_nhds, heR_ep]
    intro h0
    apply hne
    ext v
    have h1 := DFunLike.congr_fun h0 (e v)
    simpa [ContinuousLinearMap.comp_apply, eR] using h1
  have hρ₀ : IsLocalDefiningFunction 2 Ω (e p) ρ₀ := ⟨V, hV_nhds, hcd₀, hiff₀, hne₀⟩
  have hlevi₀ := (leviPscAt_iff_leviFormVec ρ₀ (e p)).mp (hlevi (e p) hep_fr ρ₀ hρ₀)
  have hfd_ρ_diff : DifferentiableAt ℝ (fderiv ℝ ρ) p := by
    obtain ⟨W, hWU, hW_open, hpW⟩ := mem_nhds_iff.mp hU
    exact (((hcd.mono hWU).fderiv_of_isOpen hW_open (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (hW_open.mem_nhds hpW)
  have hcomp_fd : HasFDerivAt (fun y : Cn n => (fderiv ℝ ρ (eR y)).comp eR)
      (((ContinuousLinearMap.compL ℝ (Cn n) (Cn n) ℝ).flip eR).comp
        ((fderiv ℝ (fderiv ℝ ρ) p).comp eR)) (e p) := by
    have h1 : HasFDerivAt (fun y : Cn n => fderiv ℝ ρ (eR y))
        ((fderiv ℝ (fderiv ℝ ρ) p).comp eR) (e p) := by
      have hp' : HasFDerivAt (fderiv ℝ ρ) (fderiv ℝ (fderiv ℝ ρ) p) (eR (e p)) := by
        rw [heR_ep]; exact hfd_ρ_diff.hasFDerivAt
      exact hp'.comp (e p) eR.hasFDerivAt
    exact ((ContinuousLinearMap.compL ℝ (Cn n) (Cn n) ℝ).flip eR).hasFDerivAt.comp (e p) h1
  have h2nd : ∀ v : Cn n,
      fderiv ℝ (fderiv ℝ ρ₀) (e p) v v = fderiv ℝ (fderiv ℝ ρ) p (eR v) (eR v) := by
    intro v
    rw [hev_fd.fderiv_eq, hcomp_fd.fderiv]
    rfl
  rw [leviPscAt_iff_leviFormVec]
  intro ξ hξ
  have hξ_d := (dFormReal_eq_zero_iff ρ p ξ).mp hξ
  have heR_I : eR (Complex.I • e ξ) = Complex.I • ξ := by
    show e.symm (Complex.I • e ξ) = Complex.I • ξ
    rw [map_smul, e.symm_apply_apply]
  have hη_d : dFormReal ρ₀ (e p) (e ξ) = 0 := by
    rw [dFormReal_eq_zero_iff, hev_fd.eq_of_nhds, heR_ep]
    refine ⟨?_, ?_⟩
    · simpa [ContinuousLinearMap.comp_apply, eR] using hξ_d.1
    · rw [ContinuousLinearMap.comp_apply, heR_I]
      exact hξ_d.2
  have hρ_at : ContDiffAt ℝ 2 ρ p := hcd.contDiffAt hU
  have hρ₀_at : ContDiffAt ℝ 2 ρ₀ (e p) := hcd₀.contDiffAt hV_nhds
  have hform_eq : leviFormVec ρ p ξ = leviFormVec ρ₀ (e p) (e ξ) := by
    rw [leviFormVec_eq_hessian ρ p hρ_at ξ, leviFormVec_eq_hessian ρ₀ (e p) hρ₀_at (e ξ),
      h2nd (e ξ), h2nd (Complex.I • e ξ), heR_I]
    change (1 / 4 : ℝ) * (fderiv ℝ (fderiv ℝ ρ) p ξ ξ +
        fderiv ℝ (fderiv ℝ ρ) p (Complex.I • ξ) (Complex.I • ξ)) =
      (1 / 4 : ℝ) * (fderiv ℝ (fderiv ℝ ρ) p (eR (e ξ)) (eR (e ξ)) +
        fderiv ℝ (fderiv ℝ ρ) p (Complex.I • ξ) (Complex.I • ξ))
    rw [show eR (e ξ) = ξ from e.symm_apply_apply ξ]
  rw [hform_eq]
  exact hlevi₀ (e ξ) hη_d

end Summary

end Catlin.Standard.Psh
