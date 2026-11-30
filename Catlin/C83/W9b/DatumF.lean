import Catlin.C83.W9b.Small
import Catlin.Standard.Holomorphic.WirtingerChain

/-!
# Catlin.C83.W9b.DatumF

Scaled smooth radial cutoff `η₀`, coordinate cutoff functions `f_j`, smooth `(0,1)`-forms
`α_j = (z_j - w_{σ,j})⁻¹ ∂̄ f_j`, exterior wedge of `(0,1)`-forms, `(0,q)`-datum `F_{σ,0}`, and
primary `(p,q)` Cauchy datum `Catlin.C83.W9.datumF` (`F_σ = dz_{I_0} ∧ F_{σ,0}`) (Definition 20.14,
blueprint `c83:aux:W9-F-def`).

## Main declarations

* `eta0 r1 s` (`η₀(s) = χ₀((s - r₁ / 2) / (r₁ / 2))`): smooth nonincreasing cutoff equal to `1` on
  `(-∞, r₁ / 2]` and `0` on `[r₁, ∞)`, with `|η₀'(s)| ≤ 2 C_χ / r₁` (`c83:aux:W9-F-def`,
  `c83:aux:W9-cauchy-1d`).
* `datumCutoffFn` (`f_j(z) = η₀(‖z_j - w_j‖ / σ)`), `datumAlphaCoeff`, and `datumAlpha`
  (`α_j = (z_j - w_j)⁻¹ ∂̄ f_j : PQForm n 0 1`), with **proved exact radial formula**
  `datumAlphaCoeff r1 w σ j z = η₀'(‖z_j - w_j‖ / σ) / (2 σ ‖z_j - w_j‖)`, global smoothness
  `contDiff_datumAlpha` (`C^∞(ℂⁿ)`), annulus support (`0` on `‖z_j - w_j‖ ≤ r₁ σ / 2` and on
  `‖z_j - w_j‖ ≥ r₁ σ`), and pointwise bound `‖datumAlphaCoeff‖ ≤ 2 C_χ / (r₁² σ²)`.
* `firstMultiIdx` (`I₀ = (1, …, p)` and `J₀ = (1, …, q)`), `wedge01Tuple` (`α₁ ∧ ⋯ ∧ α_q`), and
  `wedgeHolBasis` (`dz_{I_0} ∧ ·`).
* `datumF0` (`F_{σ,0} = h · α₁ ∧ ⋯ ∧ α_q : PQForm n 0 q`), raw helper `datumFRaw`, and primary
  blueprint node `Catlin.C83.W9.datumF fs σ h` (`[c83:aux:W9-F-def]`,
  `F_σ = dz_{I_0} ∧ F_{σ,0} : PQForm n p q`).
* Zero-`sorry` API proving key parts of `c83:aux:W9-F-lem` directly:
  `contDiffOn_datumF_of_holo` (`F_σ ∈ C^∞(Ω)`), `dbar_datumF_eq_zero_on_Ω` (`∂̄ F_σ = 0` on `Ω`),
  `datumF_eq_zero_of_norm_prime_ge` (`F_σ = 0` on `{‖z' - w'_σ‖ ≥ c' σ} ⊇ S_σ`), and
  `norm_datumF_le` (`|F_σ(z)|_E ≤ |h(z)| (2 C_χ / (r₁² σ²))^q`).
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ENNReal Topology

namespace Catlin.C83.W9

/-! ## 1. Scaled smooth cutoff `η₀(s) = χ₀((s - r₁ / 2) / (r₁ / 2))` -/

section CutoffEta0

/-- Scaled smooth cutoff `η₀(s) = χ₀((s - r₁ / 2) / (r₁ / 2))` (`c83:aux:W9-F-def`,
`c83:aux:W9-cauchy-1d`). -/
noncomputable def eta0 (r1 s : ℝ) : ℝ :=
  chi0 ((s - r1 / 2) / (r1 / 2))

theorem contDiff_eta0 (r1 : ℝ) : ContDiff ℝ ∞ (eta0 r1) :=
  contDiff_chi0.comp ((contDiff_id.sub contDiff_const).div_const (r1 / 2))

theorem eta0_nonneg (r1 s : ℝ) : 0 ≤ eta0 r1 s :=
  chi0_nonneg _

theorem eta0_le_one (r1 s : ℝ) : eta0 r1 s ≤ 1 :=
  chi0_le_one _

theorem eta0_eq_one_of_le_half {r1 s : ℝ} (hr1 : 0 < r1) (hs : s ≤ r1 / 2) :
    eta0 r1 s = 1 :=
  chi0_eq_one_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hr1).le)

@[simp] theorem eta0_zero_arg {r1 : ℝ} (hr1 : 0 ≤ r1) : eta0 r1 0 = 1 := by
  by_cases h0 : r1 = 0
  · subst h0
    simp [eta0, chi0_eq_one_of_nonpos le_rfl]
  · exact eta0_eq_one_of_le_half (lt_of_le_of_ne hr1 (Ne.symm h0)) (by positivity)

theorem eta0_eq_zero_of_ge {r1 s : ℝ} (hr1 : 0 < r1) (hs : r1 ≤ s) :
    eta0 r1 s = 0 :=
  chi0_eq_zero_of_one_le ((le_div_iff₀ (half_pos hr1)).mpr (by linarith))

@[simp] theorem eta0_zero_param (s : ℝ) : eta0 0 s = 1 := by
  simp [eta0, chi0_eq_one_of_nonpos le_rfl]

theorem hasDerivAt_eta0 {r1 : ℝ} (hr1 : r1 ≠ 0) (s : ℝ) :
    HasDerivAt (eta0 r1) (deriv chi0 ((s - r1 / 2) / (r1 / 2)) * (2 / r1)) s := by
  have hlin : (fun t : ℝ => (t - r1 / 2) / (r1 / 2)) = fun t => (2 / r1) * t - 1 := by
    funext t
    field_simp [hr1]
  have hd_aff : HasDerivAt (fun t : ℝ => (t - r1 / 2) / (r1 / 2)) (2 / r1) s := by
    rw [hlin]
    simpa using ((hasDerivAt_id s).const_mul (2 / r1)).sub_const (1 : ℝ)
  have hd_chi : HasDerivAt chi0 (deriv chi0 ((s - r1 / 2) / (r1 / 2)))
      ((s - r1 / 2) / (r1 / 2)) :=
    (contDiff_chi0.differentiable (by simp) _).hasDerivAt
  exact hd_chi.comp s hd_aff

theorem deriv_eta0 {r1 : ℝ} (hr1 : r1 ≠ 0) (s : ℝ) :
    deriv (eta0 r1) s = deriv chi0 ((s - r1 / 2) / (r1 / 2)) * (2 / r1) :=
  (hasDerivAt_eta0 hr1 s).deriv

theorem deriv_eta0_eq_zero_of_lt_half {r1 s : ℝ} (hr1 : 0 < r1) (hs : s < r1 / 2) :
    deriv (eta0 r1) s = 0 := by
  rw [deriv_eta0 hr1.ne',
    deriv_chi0_eq_zero_of_lt_zero (div_neg_of_neg_of_pos (by linarith) (half_pos hr1)), zero_mul]

theorem deriv_eta0_eq_zero_of_gt {r1 s : ℝ} (hr1 : 0 < r1) (hs : r1 < s) :
    deriv (eta0 r1) s = 0 := by
  have hgt : 1 < (s - r1 / 2) / (r1 / 2) := (lt_div_iff₀ (half_pos hr1)).mpr (by linarith)
  rw [deriv_eta0 hr1.ne', deriv_chi0_eq_zero_of_one_lt hgt, zero_mul]

theorem deriv_eta0_eq_zero_of_le_half {r1 s : ℝ} (hr1 : 0 < r1) (hs : s ≤ r1 / 2) :
    deriv (eta0 r1) s = 0 := by
  rcases lt_or_eq_of_le hs with hlt | rfl
  · exact deriv_eta0_eq_zero_of_lt_half hr1 hlt
  · have hcont : Continuous (deriv (eta0 r1)) := (contDiff_eta0 r1).continuous_deriv (by simp)
    have hcl : IsClosed {t : ℝ | deriv (eta0 r1) t = 0} := isClosed_eq hcont continuous_const
    have hmem : r1 / 2 ∈ closure (Set.Iio (r1 / 2)) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨r1 / 2 - ε / 2, by change r1 / 2 - ε / 2 < r1 / 2; linarith, ?_⟩
      rw [Real.dist_eq, show r1 / 2 - (r1 / 2 - ε / 2) = ε / 2 by ring, abs_of_pos (half_pos hε)]
      linarith
    exact closure_minimal (fun t (ht : t < r1 / 2) => deriv_eta0_eq_zero_of_lt_half hr1 ht) hcl hmem

theorem deriv_eta0_eq_zero_of_ge {r1 s : ℝ} (hr1 : 0 < r1) (hs : r1 ≤ s) :
    deriv (eta0 r1) s = 0 := by
  rcases lt_or_eq_of_le hs with hlt | rfl
  · exact deriv_eta0_eq_zero_of_gt hr1 hlt
  · have hcont : Continuous (deriv (eta0 r1)) := (contDiff_eta0 r1).continuous_deriv (by simp)
    have hcl : IsClosed {t : ℝ | deriv (eta0 r1) t = 0} := isClosed_eq hcont continuous_const
    have hmem : r1 ∈ closure (Set.Ioi r1) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨r1 + ε / 2, by change r1 < r1 + ε / 2; linarith, ?_⟩
      rw [Real.dist_eq, show r1 - (r1 + ε / 2) = -(ε / 2) by ring, abs_neg,
        abs_of_pos (half_pos hε)]
      linarith
    exact closure_minimal (fun t (ht : r1 < t) => deriv_eta0_eq_zero_of_gt hr1 ht) hcl hmem

/-- Derivative bound `|η₀'(s)| ≤ 2 C_χ / r₁` for `r₁ > 0` (`c83:aux:W9-F-def`). -/
theorem abs_deriv_eta0_le {r1 : ℝ} (hr1 : 0 < r1) (s : ℝ) :
    |deriv (eta0 r1) s| ≤ 2 * constCChi / r1 := by
  rw [deriv_eta0 hr1.ne', abs_mul, abs_of_pos (div_pos two_pos hr1)]
  calc |deriv chi0 ((s - r1 / 2) / (r1 / 2))| * (2 / r1)
      ≤ constCChi * (2 / r1) :=
        mul_le_mul_of_nonneg_right (abs_deriv_chi0_le_constCChi _) (div_nonneg zero_le_two hr1.le)
    _ = 2 * constCChi / r1 := by ring

end CutoffEta0

/-! ## 2. Coordinate cutoffs `f_j`, `(0,1)`-forms `α_j`, and exterior wedge helpers -/

section AlphaAndWedge

variable {n p q : ℕ}

/-- Embed a scalar function `g : ℂⁿ → ℂ` as a `(0, 0)`-form on `ℂⁿ`. -/
def scalarPQForm (g : Cn n → ℂ) : PQForm n 0 0 :=
  PQForm.ofCoeff fun _ _ => g

/-- Singleton `1`-element multi-index `{k} : MultiIdx n 1`. -/
def singletonMultiIdx (k : Fin n) : MultiIdx n 1 :=
  ⟨{k}, Finset.card_singleton k⟩

/-- Initial strictly increasing multi-index `(0, …, m - 1) : MultiIdx n m` (`I₀ = (1, …, p)` and
`J₀ = (1, …, q)` in `1`-based blueprint notation; `c83:aux:W9-F-def`). -/
def firstMultiIdx {m : ℕ} (hm : m ≤ n) : MultiIdx n m :=
  MultiIdx.ofTuple (Fin.castLE_injective hm)

@[simp] theorem toTuple_firstMultiIdx {m : ℕ} (hm : m ≤ n) :
    (firstMultiIdx hm).toTuple = Fin.castLE hm :=
  MultiIdx.toTuple_ofTuple_of_strictMono (Fin.strictMono_castLE hm)

@[simp] theorem mem_firstMultiIdx_iff {m : ℕ} (hm : m ≤ n) (k : Fin n) :
    k ∈ (firstMultiIdx hm).1 ↔ k.val < m := by
  rw [firstMultiIdx, MultiIdx.mem_ofTuple]
  constructor
  · rintro ⟨r, rfl⟩
    exact r.isLt
  · intro hk
    exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩

@[simp] theorem dbarCoord_scalarPQForm_coeff (g : Cn n → ℂ) (k : Fin n) (z : Cn n) :
    PQForm.coeff (C87.dbarCoord (scalarPQForm g)) default (singletonMultiIdx k) z =
      dzbar k g z := by
  rw [C87.dbarCoord_coeff, koszulSign_zero, one_mul]
  have hsc : ∀ x ∈ (singletonMultiIdx k).1.attach,
      wedgeSign (singletonMultiIdx k).1 x.1 *
        dzbar x.1 (PQForm.coeff (scalarPQForm g) default
          (MultiIdx.erase (singletonMultiIdx k) x.1 x.2)) z =
      wedgeSign ({k} : Finset (Fin n)) x.1 * dzbar x.1 g z := by
    intro x _
    rw [show scalarPQForm g = PQForm.ofCoeff (fun _ _ => g) from rfl, PQForm.coeff_ofCoeff]
    rfl
  rw [Finset.sum_congr rfl hsc,
    show (singletonMultiIdx k).1 = ({k} : Finset (Fin n)) from rfl,
    Finset.sum_attach ({k} : Finset (Fin n))
      (fun x => wedgeSign ({k} : Finset (Fin n)) x * dzbar x g z),
    Finset.sum_singleton]
  have hws : wedgeSign ({k} : Finset (Fin n)) k = 1 := by
    simpa using wedgeSign_insert_self (∅ : Finset (Fin n)) k
  rw [hws, one_mul]

private theorem fderiv_apply_eq_zero_of_const_line {F : Cn n → ℂ} {z v : Cn n}
    (hconst : ∀ t : ℝ, F (z + t • v) = F z) :
    fderiv ℝ F z v = 0 := by
  by_cases hd : DifferentiableAt ℝ F z
  · have h1 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hf0 : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • v) := by
      simpa using hd.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => F (z + t • v)) (fderiv ℝ F z v) 0 :=
      hf0.comp_hasDerivAt 0 h1
    have heq : (fun t : ℝ => F (z + t • v)) = fun _ : ℝ => F z := funext hconst
    rw [heq] at hcomp
    exact hcomp.unique (hasDerivAt_const 0 (F z))
  · simp [fderiv_zero_of_not_differentiableAt hd]

/-- If `F : ℂⁿ → ℂ` is constant along `Re z_k` and `Im z_k`, then `dzbar k F z = 0`. -/
theorem dzbar_eq_zero_of_indep_coord {F : Cn n → ℂ} {z : Cn n} {k : Fin n}
    (hre : ∀ t : ℝ, F (z + t • Cn.e k) = F z)
    (him : ∀ t : ℝ, F (z + t • (Complex.I • Cn.e k)) = F z) :
    dzbar k F z = 0 := by
  simp only [dzbar, dzbarDir, fderiv_apply_eq_zero_of_const_line hre,
    fderiv_apply_eq_zero_of_const_line him, mul_zero, add_zero]

/-- Coordinate cutoff `f_j(z) = η₀(‖z_j - w_j‖ / σ)` (`c83:aux:W9-F-def`). -/
noncomputable def datumCutoffFn (r1 : ℝ) (w : Cn n) (σ : ℝ) (j : Fin n) (z : Cn n) : ℝ :=
  eta0 r1 (‖z j - w j‖ / σ)

/-- Scalar `(0,1)`-coefficient `a_j(z) = (z_j - w_j)⁻¹ (∂ f_j / ∂ z̄_j)(z)` of `α_j`
(`c83:aux:W9-F-def`). -/
noncomputable def datumAlphaCoeff (r1 : ℝ) (w : Cn n) (σ : ℝ) (j : Fin n) (z : Cn n) : ℂ :=
  (z j - w j)⁻¹ * dzbar j (cplx (datumCutoffFn r1 w σ j)) z

/-- Smooth `(0,1)`-form `α_j = (z_j - w_j)⁻¹ ∂̄ f_j` on `ℂⁿ` (`c83:aux:W9-F-def`). -/
noncomputable def datumAlpha (r1 : ℝ) (w : Cn n) (σ : ℝ) (j : Fin n) : PQForm n 0 1 :=
  fun z => ((z j - w j)⁻¹ : ℂ) • C87.dbarCoord (scalarPQForm (cplx (datumCutoffFn r1 w σ j))) z

theorem dzbar_datumCutoffFn_of_ne (r1 : ℝ) (w : Cn n) (σ : ℝ) {j k : Fin n} (hne : k ≠ j)
    (z : Cn n) :
    dzbar k (cplx (datumCutoffFn r1 w σ j)) z = 0 := by
  refine dzbar_eq_zero_of_indep_coord (fun t => ?_) (fun t => ?_)
  · have hcoord : (z + t • Cn.e k) j = z j := by simp [Cn.e, hne.symm]
    simp [cplx, datumCutoffFn, hcoord]
  · have hcoord : (z + t • (Complex.I • Cn.e k)) j = z j := by simp [Cn.e, hne.symm]
    simp [cplx, datumCutoffFn, hcoord]

/-- Every `K : MultiIdx n 1` is `singletonMultiIdx k` for a unique `k : Fin n`. -/
theorem eq_singletonMultiIdx_of_card_one (K : MultiIdx n 1) :
    ∃ k : Fin n, K = singletonMultiIdx k := by
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp K.2
  exact ⟨k, MultiIdx.ext hk⟩

/-- `α_j = a_j(z) d z̄_j`: its `(∅, K)`-coefficient is `datumAlphaCoeff` if `K = {j}` and `0`
otherwise (`c83:aux:W9-F-lem` Step 4). -/
theorem datumAlpha_coeff (r1 : ℝ) (w : Cn n) (σ : ℝ) (j : Fin n) (K : MultiIdx n 1) (z : Cn n) :
    PQForm.coeff (datumAlpha r1 w σ j) default K z =
      if K = singletonMultiIdx j then datumAlphaCoeff r1 w σ j z else 0 := by
  obtain ⟨k, rfl⟩ := eq_singletonMultiIdx_of_card_one K
  change (z j - w j)⁻¹ *
    PQForm.coeff (C87.dbarCoord (scalarPQForm (cplx (datumCutoffFn r1 w σ j))))
      default (singletonMultiIdx k) z = _
  rw [dbarCoord_scalarPQForm_coeff]
  by_cases hkj : k = j
  · subst hkj
    simp [datumAlphaCoeff]
  · have hne : singletonMultiIdx k ≠ singletonMultiIdx j := fun h =>
      hkj (Finset.singleton_injective (congrArg Subtype.val h))
    rw [dzbar_datumCutoffFn_of_ne r1 w σ hkj z, mul_zero]
    simp [hne]

@[simp] theorem datumAlpha_coeff_self (r1 : ℝ) (w : Cn n) (σ : ℝ) (j : Fin n) (z : Cn n) :
    PQForm.coeff (datumAlpha r1 w σ j) default (singletonMultiIdx j) z =
      datumAlphaCoeff r1 w σ j z := by
  rw [datumAlpha_coeff]
  simp

private theorem complex_norm_eq_sqrt_re_im_sq (ζ : ℂ) :
    ‖ζ‖ = Real.sqrt (ζ.re ^ 2 + ζ.im ^ 2) := by
  have hsq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg ζ)]

/-- Away from `{z_j = w_j}`, `datumCutoffFn` is `C^∞`. -/
theorem contDiffOn_datumCutoffFn_compl (r1 : ℝ) (w : Cn n) (σ : ℝ) (j : Fin n) :
    ContDiffOn ℝ ∞ (datumCutoffFn r1 w σ j) {z : Cn n | z j ≠ w j} := by
  let U : Set (Cn n) := {z : Cn n | z j ≠ w j}
  have hre : ContDiff ℝ ∞ (fun z : Cn n => (z j - w j).re) :=
    ((Complex.reCLM.comp
      ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ)).contDiff).sub contDiff_const
  have him : ContDiff ℝ ∞ (fun z : Cn n => (z j - w j).im) :=
    ((Complex.imCLM.comp
      ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ)).contDiff).sub contDiff_const
  have hsq : ContDiff ℝ ∞ (fun z : Cn n => (z j - w j).re ^ 2 + (z j - w j).im ^ 2) :=
    (hre.pow 2).add (him.pow 2)
  have hnorm : ContDiffOn ℝ ∞ (fun z : Cn n => ‖z j - w j‖) U := by
    have heq : (fun z : Cn n => ‖z j - w j‖) =
        fun z => Real.sqrt ((z j - w j).re ^ 2 + (z j - w j).im ^ 2) :=
      funext fun z => complex_norm_eq_sqrt_re_im_sq (z j - w j)
    rw [heq]
    intro z hz
    have hpos : 0 < (z j - w j).re ^ 2 + (z j - w j).im ^ 2 := by
      have hnsq : (z j - w j).re ^ 2 + (z j - w j).im ^ 2 = ‖z j - w j‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      rw [hnsq]
      exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) 2
    exact (Real.contDiffAt_sqrt hpos.ne').comp_contDiffWithinAt z (hsq.contDiffOn z hz)
  exact (contDiff_eta0 r1).comp_contDiffOn (hnorm.div_const σ)

private theorem hasDerivAt_eta0_sqrt {r1 σ a b : ℝ} (hpos : 0 < a ^ 2 + b ^ 2) :
    HasDerivAt (fun t : ℝ => eta0 r1 (Real.sqrt ((a + t) ^ 2 + b ^ 2) / σ))
      (deriv (eta0 r1) (Real.sqrt (a ^ 2 + b ^ 2) / σ) *
        (a / (σ * Real.sqrt (a ^ 2 + b ^ 2)))) 0 := by
  set s := Real.sqrt (a ^ 2 + b ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have ha0 : (a + 0) ^ 2 + b ^ 2 = a ^ 2 + b ^ 2 := by ring
  have hsq_d : HasDerivAt (fun t : ℝ => (a + t) ^ 2 + b ^ 2) (2 * a) 0 := by
    have hp := ((hasDerivAt_id (0 : ℝ)).const_add a).pow 2
    simpa using hp.add_const (b ^ 2)
  have hsqrt_d : HasDerivAt (fun t : ℝ => Real.sqrt ((a + t) ^ 2 + b ^ 2))
      ((1 / (2 * s)) * (2 * a)) 0 := by
    have hs : HasDerivAt Real.sqrt (1 / (2 * s)) ((a + 0) ^ 2 + b ^ 2) := by
      rw [ha0]
      exact Real.hasDerivAt_sqrt hpos.ne'
    have hcomp := HasDerivAt.comp (0 : ℝ) hs hsq_d
    exact hcomp
  have hdiv_d : HasDerivAt (fun t : ℝ => Real.sqrt ((a + t) ^ 2 + b ^ 2) / σ)
      (a / (σ * s)) 0 := by
    have hd := hsqrt_d.div_const σ
    have hsimp : ((1 / (2 * s)) * (2 * a)) / σ = a / (σ * s) := by
      field_simp [hs_pos.ne']
    rwa [hsimp] at hd
  have he0 : Real.sqrt ((a + 0) ^ 2 + b ^ 2) / σ = s / σ := by
    rw [ha0]
  have hd_e : HasDerivAt (eta0 r1) (deriv (eta0 r1) (s / σ))
      (Real.sqrt ((a + 0) ^ 2 + b ^ 2) / σ) := by
    rw [he0]
    exact ((contDiff_eta0 r1).differentiable (by simp) (s / σ)).hasDerivAt
  have hres := HasDerivAt.comp (0 : ℝ) hd_e hdiv_d
  exact hres

/-- Exact radial formula for `datumAlphaCoeff`: when `r₁ ≠ 0` and `0 < σ`,
`a_j(z) = η₀'(‖z_j - w_j‖ / σ) / (2 σ ‖z_j - w_j‖)` for **every** `z ∈ ℂⁿ` (`c83:aux:W9-F-lem`
Step 4, `c83:aux:W9-cauchy-1d` Step 1). -/
theorem datumAlphaCoeff_eq_radial {r1 σ : ℝ} (_hr1 : r1 ≠ 0) (_hσ : 0 < σ) (w : Cn n)
    (j : Fin n) (z : Cn n) :
    datumAlphaCoeff r1 w σ j z =
      ((deriv (eta0 r1) (‖z j - w j‖ / σ) / (2 * σ * ‖z j - w j‖) : ℝ) : ℂ) := by
  set u : ℂ := z j - w j
  by_cases hu : u = 0
  · simp [datumAlphaCoeff, u, hu]
  · have hzj : z j ≠ w j := sub_ne_zero.mp hu
    have hU_open : IsOpen {z' : Cn n | z' j ≠ w j} :=
      isClosed_singleton.isOpen_compl.preimage ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous)
    have hdiff_f : DifferentiableAt ℝ (cplx (datumCutoffFn r1 w σ j)) z :=
      (((contDiffOn_datumCutoffFn_compl r1 w σ j).cplx).differentiableOn (by simp)).differentiableAt
        (hU_open.mem_nhds hzj)
    have hnu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have husq : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have husq_pos : 0 < u.re ^ 2 + u.im ^ 2 := by
      rw [husq]
      exact pow_pos hnu_pos 2
    have hsqrt_u : Real.sqrt (u.re ^ 2 + u.im ^ 2) = ‖u‖ := by
      rw [husq, Real.sqrt_sq hnu_pos.le]
    -- 1D derivative along `Cn.e j` (`Re z_j`):
    have hdf_re : fderiv ℝ (cplx (datumCutoffFn r1 w σ j)) z (Cn.e j) =
        ((deriv (eta0 r1) (‖u‖ / σ) * (u.re / (σ * ‖u‖)) : ℝ) : ℂ) := by
      have hcomp1 : HasDerivAt (fun t : ℝ => cplx (datumCutoffFn r1 w σ j) (z + t • Cn.e j))
          (fderiv ℝ (cplx (datumCutoffFn r1 w σ j)) z (Cn.e j)) 0 := by
        have hl : HasDerivAt (fun t : ℝ => z + t • Cn.e j) (Cn.e j) 0 := by
          simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (Cn.e j)).const_add z
        have hf0 : HasFDerivAt (cplx (datumCutoffFn r1 w σ j))
            (fderiv ℝ (cplx (datumCutoffFn r1 w σ j)) z) (z + (0 : ℝ) • Cn.e j) := by
          simpa using hdiff_f.hasFDerivAt
        exact hf0.comp_hasDerivAt 0 hl
      have hfn_eq : (fun t : ℝ => cplx (datumCutoffFn r1 w σ j) (z + t • Cn.e j)) =
          fun t : ℝ => ((eta0 r1 (Real.sqrt ((u.re + t) ^ 2 + u.im ^ 2) / σ) : ℝ) : ℂ) := by
        funext t
        have hc : (z + t • Cn.e j) j - w j = u + (t : ℂ) := by
          simp [u, Cn.e, Complex.real_smul]
          ring
        simp only [cplx, datumCutoffFn, hc, complex_norm_eq_sqrt_re_im_sq]
        simp
      have heta_d : HasDerivAt
          (fun t : ℝ => eta0 r1 (Real.sqrt ((u.re + t) ^ 2 + u.im ^ 2) / σ))
          (deriv (eta0 r1) (‖u‖ / σ) * (u.re / (σ * ‖u‖))) 0 := by
        have hd := hasDerivAt_eta0_sqrt (r1 := r1) (σ := σ) husq_pos
        rwa [hsqrt_u] at hd
      have hcplx_d : HasDerivAt
          (fun t : ℝ => ((eta0 r1 (Real.sqrt ((u.re + t) ^ 2 + u.im ^ 2) / σ) : ℝ) : ℂ))
          ((deriv (eta0 r1) (‖u‖ / σ) * (u.re / (σ * ‖u‖)) : ℝ) : ℂ) 0 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) heta_d
      rw [hfn_eq] at hcomp1
      exact hcomp1.unique hcplx_d
    -- 1D derivative along `Complex.I • Cn.e j` (`Im z_j`):
    have hdf_im : fderiv ℝ (cplx (datumCutoffFn r1 w σ j)) z (Complex.I • Cn.e j) =
        ((deriv (eta0 r1) (‖u‖ / σ) * (u.im / (σ * ‖u‖)) : ℝ) : ℂ) := by
      have hcomp1 : HasDerivAt
          (fun t : ℝ => cplx (datumCutoffFn r1 w σ j) (z + t • (Complex.I • Cn.e j)))
          (fderiv ℝ (cplx (datumCutoffFn r1 w σ j)) z (Complex.I • Cn.e j)) 0 := by
        have hl : HasDerivAt (fun t : ℝ => z + t • (Complex.I • Cn.e j))
            (Complex.I • Cn.e j) 0 := by
          simpa [one_smul] using
            ((hasDerivAt_id (0 : ℝ)).smul_const (Complex.I • Cn.e j)).const_add z
        have hf0 : HasFDerivAt (cplx (datumCutoffFn r1 w σ j))
            (fderiv ℝ (cplx (datumCutoffFn r1 w σ j)) z)
            (z + (0 : ℝ) • (Complex.I • Cn.e j)) := by
          simpa using hdiff_f.hasFDerivAt
        exact hf0.comp_hasDerivAt 0 hl
      have hfn_eq : (fun t : ℝ => cplx (datumCutoffFn r1 w σ j) (z + t • (Complex.I • Cn.e j))) =
          fun t : ℝ => ((eta0 r1 (Real.sqrt ((u.im + t) ^ 2 + u.re ^ 2) / σ) : ℝ) : ℂ) := by
        funext t
        have hc : (z + t • (Complex.I • Cn.e j)) j - w j = u + (t : ℂ) * Complex.I := by
          simp [u, Cn.e, Complex.real_smul]
          ring
        simp only [cplx, datumCutoffFn, hc, complex_norm_eq_sqrt_re_im_sq]
        simp [add_comm]
      have husq_im : 0 < u.im ^ 2 + u.re ^ 2 := by linarith
      have hsqrt_im : Real.sqrt (u.im ^ 2 + u.re ^ 2) = ‖u‖ := by
        rw [add_comm, hsqrt_u]
      have heta_d : HasDerivAt
          (fun t : ℝ => eta0 r1 (Real.sqrt ((u.im + t) ^ 2 + u.re ^ 2) / σ))
          (deriv (eta0 r1) (‖u‖ / σ) * (u.im / (σ * ‖u‖))) 0 := by
        have hd := hasDerivAt_eta0_sqrt (r1 := r1) (σ := σ) husq_im
        rwa [hsqrt_im] at hd
      have hcplx_d : HasDerivAt
          (fun t : ℝ => ((eta0 r1 (Real.sqrt ((u.im + t) ^ 2 + u.re ^ 2) / σ) : ℝ) : ℂ))
          ((deriv (eta0 r1) (‖u‖ / σ) * (u.im / (σ * ‖u‖)) : ℝ) : ℂ) 0 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) heta_d
      rw [hfn_eq] at hcomp1
      exact hcomp1.unique hcplx_d
    -- Combine into `dzbar j` and cancel `u⁻¹ * u = 1`:
    have hdzbar : dzbar j (cplx (datumCutoffFn r1 w σ j)) z =
        ((deriv (eta0 r1) (‖u‖ / σ) / (2 * σ * ‖u‖) : ℝ) : ℂ) * u := by
      simp only [dzbar, dzbarDir, hdf_re, hdf_im]
      set d := deriv (eta0 r1) (‖u‖ / σ)
      calc (1 / 2 : ℂ) * (((d * (u.re / (σ * ‖u‖)) : ℝ) : ℂ) +
              Complex.I * ((d * (u.im / (σ * ‖u‖)) : ℝ) : ℂ))
          = ((d / (2 * σ * ‖u‖) : ℝ) : ℂ) *
              ((u.re : ℂ) + (u.im : ℂ) * Complex.I) := by
              push_cast
              ring
        _ = ((d / (2 * σ * ‖u‖) : ℝ) : ℂ) * u := by
              rw [Complex.re_add_im u]
    change u⁻¹ * dzbar j (cplx (datumCutoffFn r1 w σ j)) z =
      ((deriv (eta0 r1) (‖u‖ / σ) / (2 * σ * ‖u‖) : ℝ) : ℂ)
    rw [hdzbar, mul_comm _ u, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]

/-- For `σ ≤ 0` and `0 ≤ r₁`, `datumCutoffFn` is identically `1`, so `datumAlphaCoeff = 0` and
`datumAlpha = 0`. -/
theorem datumAlphaCoeff_of_nonpos_σ {r1 σ : ℝ} (hr1 : 0 ≤ r1) (hσ : σ ≤ 0)
    (w : Cn n) (j : Fin n) (z : Cn n) :
    datumAlphaCoeff r1 w σ j z = 0 := by
  have hconst : cplx (datumCutoffFn r1 w σ j) = fun _ : Cn n => (1 : ℂ) := by
    funext z'
    simp only [cplx, datumCutoffFn]
    by_cases h0 : r1 = 0
    · subst h0
      simp
    · have hr1_pos : 0 < r1 := lt_of_le_of_ne hr1 (Ne.symm h0)
      have hdiv : ‖z' j - w j‖ / σ ≤ r1 / 2 :=
        (div_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hσ).trans (half_pos hr1_pos).le
      rw [eta0_eq_one_of_le_half hr1_pos hdiv, Complex.ofReal_one]
  unfold datumAlphaCoeff
  rw [hconst, dzbar, dzbarDir_const, mul_zero]

theorem datumAlpha_of_nonpos_σ {r1 σ : ℝ} (hr1 : 0 ≤ r1) (hσ : σ ≤ 0)
    (w : Cn n) (j : Fin n) :
    datumAlpha r1 w σ j = 0 := by
  apply PQForm.ext
  intro I K
  funext z
  have hI : I = default := Subsingleton.elim I default
  subst hI
  rw [datumAlpha_coeff]
  split_ifs
  · exact datumAlphaCoeff_of_nonpos_σ hr1 hσ w j z
  · rfl

/-- `α_j` vanishes where `‖z_j - w_j‖ ≤ r₁ σ / 2` (`c83:aux:W9-F-def`). -/
theorem datumAlphaCoeff_eq_zero_of_le_half {r1 σ : ℝ} (hr1 : 0 < r1) (hσ : 0 < σ)
    (w : Cn n) (j : Fin n) {z : Cn n} (hz : ‖z j - w j‖ ≤ r1 * σ / 2) :
    datumAlphaCoeff r1 w σ j z = 0 := by
  rw [datumAlphaCoeff_eq_radial hr1.ne' hσ]
  have hle : ‖z j - w j‖ / σ ≤ r1 / 2 := by
    rw [div_le_iff₀ hσ]
    linarith
  rw [deriv_eta0_eq_zero_of_le_half hr1 hle, zero_div, Complex.ofReal_zero]

/-- `α_j` vanishes where `‖z_j - w_j‖ ≥ r₁ σ` (`c83:aux:W9-F-lem` Step 3). -/
theorem datumAlphaCoeff_eq_zero_of_ge {r1 σ : ℝ} (hr1 : 0 < r1) (hσ : 0 < σ)
    (w : Cn n) (j : Fin n) {z : Cn n} (hz : r1 * σ ≤ ‖z j - w j‖) :
    datumAlphaCoeff r1 w σ j z = 0 := by
  rw [datumAlphaCoeff_eq_radial hr1.ne' hσ]
  have hge : r1 ≤ ‖z j - w j‖ / σ := (le_div_iff₀ hσ).mpr hz
  rw [deriv_eta0_eq_zero_of_ge hr1 hge, zero_div, Complex.ofReal_zero]

theorem datumAlpha_eq_zero_of_le_half {r1 σ : ℝ} (hr1 : 0 < r1) (hσ : 0 < σ)
    (w : Cn n) (j : Fin n) {z : Cn n} (hz : ‖z j - w j‖ ≤ r1 * σ / 2) :
    datumAlpha r1 w σ j z = 0 := by
  apply FormFiber.ext
  intro I K
  have hI : I = default := Subsingleton.elim I default
  subst hI
  change PQForm.coeff (datumAlpha r1 w σ j) default K z = 0
  rw [datumAlpha_coeff]
  split_ifs
  · exact datumAlphaCoeff_eq_zero_of_le_half hr1 hσ w j hz
  · rfl

theorem datumAlpha_eq_zero_of_ge {r1 σ : ℝ} (hr1 : 0 < r1) (hσ : 0 < σ)
    (w : Cn n) (j : Fin n) {z : Cn n} (hz : r1 * σ ≤ ‖z j - w j‖) :
    datumAlpha r1 w σ j z = 0 := by
  apply FormFiber.ext
  intro I K
  have hI : I = default := Subsingleton.elim I default
  subst hI
  change PQForm.coeff (datumAlpha r1 w σ j) default K z = 0
  rw [datumAlpha_coeff]
  split_ifs
  · exact datumAlphaCoeff_eq_zero_of_ge hr1 hσ w j hz
  · rfl

/-- Global `C^∞(ℂⁿ)` smoothness of `datumAlphaCoeff` (`0 < r₁`; `c83:aux:W9-F-def`). -/
theorem contDiff_datumAlphaCoeff {r1 : ℝ} (hr1 : 0 < r1) (w : Cn n) (σ : ℝ) (j : Fin n) :
    ContDiff ℝ ∞ (datumAlphaCoeff r1 w σ j) := by
  by_cases hσ : 0 < σ
  · rw [← contDiffOn_univ]
    intro z _
    by_cases hz : z j = w j
    · -- On the open ball `{‖z' j - w j‖ < r1 * σ / 2}`, `datumAlphaCoeff = 0`:
      let B : Set (Cn n) := {z' : Cn n | ‖z' j - w j‖ < r1 * σ / 2}
      have hB_open : IsOpen B :=
        isOpen_lt ((((EuclideanSpace.proj (𝕜 := ℂ) j).continuous).sub continuous_const).norm)
          continuous_const
      have hzB : z ∈ B := by
        change ‖z j - w j‖ < r1 * σ / 2
        rw [hz, sub_self, norm_zero]
        positivity
      have hev : datumAlphaCoeff r1 w σ j =ᶠ[𝓝 z] (0 : Cn n → ℂ) := by
        filter_upwards [hB_open.mem_nhds hzB] with z' hz'
        exact datumAlphaCoeff_eq_zero_of_le_half hr1 hσ w j (le_of_lt hz')
      exact ((contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev).contDiffWithinAt
    · -- On `{z' j ≠ w j}`, both `(z' j - w j)⁻¹` and `dzbar j (cplx f_j)` are `C^∞`:
      let U : Set (Cn n) := {z' : Cn n | z' j ≠ w j}
      have hU_open : IsOpen U :=
        isClosed_singleton.isOpen_compl.preimage ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous)
      have hsub_cd : ContDiffOn ℝ ∞ (fun z' : Cn n => z' j - w j) U :=
        (((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).contDiff.sub contDiff_const).contDiffOn
      have hinv_cd : ContDiffOn ℝ ∞ (fun z' : Cn n => (z' j - w j)⁻¹) U :=
        hsub_cd.inv fun z' hz' => sub_ne_zero.mpr hz'
      have hdzb_cd : ContDiffOn ℝ ∞ (dzbar j (cplx (datumCutoffFn r1 w σ j))) U :=
        ((contDiffOn_datumCutoffFn_compl r1 w σ j).cplx).dzbar hU_open j
      exact ((hinv_cd.mul hdzb_cd).contDiffAt (hU_open.mem_nhds hz)).contDiffWithinAt
  · have hzero : datumAlphaCoeff r1 w σ j = 0 :=
      funext fun z => datumAlphaCoeff_of_nonpos_σ hr1.le (not_lt.mp hσ) w j z
    rw [hzero]
    exact contDiff_const

/-- Global `C^∞(ℂⁿ)` smoothness of `α_j` (`c83:aux:W9-F-def`). -/
theorem contDiff_datumAlpha {r1 : ℝ} (hr1 : 0 < r1) (w : Cn n) (σ : ℝ) (j : Fin n) :
    ContDiff ℝ ∞ (datumAlpha r1 w σ j) := by
  rw [← contDiffOn_univ, PQForm.contDiffOn_iff_coeff]
  intro I K
  have hI : I = default := Subsingleton.elim I default
  subst hI
  have hfn : PQForm.coeff (datumAlpha r1 w σ j) default K =
      if K = singletonMultiIdx j then datumAlphaCoeff r1 w σ j else 0 := by
    funext z
    rw [datumAlpha_coeff]
    split_ifs <;> rfl
  rw [hfn]
  split_ifs
  · exact (contDiff_datumAlphaCoeff hr1 w σ j).contDiffOn
  · exact contDiffOn_const

/-- Pointwise bound `‖a_j(z)‖ ≤ 2 C_χ / (r₁² σ²)` (`c83:aux:W9-F-lem` Step 4). -/
theorem norm_datumAlphaCoeff_le {r1 σ : ℝ} (hr1 : 0 < r1) (hσ : 0 < σ)
    (w : Cn n) (j : Fin n) (z : Cn n) :
    ‖datumAlphaCoeff r1 w σ j z‖ ≤ 2 * constCChi / (r1 ^ 2 * σ ^ 2) := by
  by_cases hlt : ‖z j - w j‖ < r1 * σ / 2
  · rw [datumAlphaCoeff_eq_zero_of_le_half hr1 hσ w j hlt.le, norm_zero]
    have := constCChi_pos
    positivity
  · have hge : r1 * σ / 2 ≤ ‖z j - w j‖ := not_lt.mp hlt
    have hden_ge : r1 * σ ^ 2 ≤ 2 * σ * ‖z j - w j‖ := by
      calc r1 * σ ^ 2
          = 2 * σ * (r1 * σ / 2) := by ring
        _ ≤ 2 * σ * ‖z j - w j‖ := mul_le_mul_of_nonneg_left hge (by positivity)
    have hden_pos : 0 < r1 * σ ^ 2 := by positivity
    rw [datumAlphaCoeff_eq_radial hr1.ne' hσ, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (lt_of_lt_of_le hden_pos hden_ge)]
    calc |deriv (eta0 r1) (‖z j - w j‖ / σ)| / (2 * σ * ‖z j - w j‖)
        ≤ (2 * constCChi / r1) / (2 * σ * ‖z j - w j‖) :=
          div_le_div_of_nonneg_right (abs_deriv_eta0_le hr1 _) (lt_of_lt_of_le hden_pos hden_ge).le
      _ ≤ (2 * constCChi / r1) / (r1 * σ ^ 2) :=
          div_le_div_of_nonneg_left (by have := constCChi_pos; positivity) hden_pos hden_ge
      _ = 2 * constCChi / (r1 ^ 2 * σ ^ 2) := by
          rw [div_div]
          congr 1
          ring

/-- Exterior wedge product `α₁ ∧ ⋯ ∧ α_q : PQForm n 0 q` of an ordered `q`-tuple of `(0,1)`-forms,
whose `(∅, J)`-coefficient is `det (α_r(∂_{z̄_{J_s}}))_{r,s}` (`c83:aux:W9-F-def`). -/
noncomputable def wedge01Tuple (α : Fin q → PQForm n 0 1) : PQForm n 0 q :=
  PQForm.ofCoeff fun _ J z =>
    (Matrix.of fun r s : Fin q =>
      PQForm.coeff (α r) default (singletonMultiIdx (J.toTuple s)) z).det

/-- Left wedge `dz_{I_0} ∧ u₀ : PQForm n p q` of a coordinate `(p,0)`-basis form `dz_{I_0}` with a
`(0,q)`-form `u₀` (`c83:aux:W9-F-def`). -/
def wedgeHolBasis (I₀ : MultiIdx n p) (u₀ : PQForm n 0 q) : PQForm n p q :=
  PQForm.ofCoeff fun I J z =>
    if I = I₀ then PQForm.coeff u₀ default J z else 0

/-- Wedge product `α₁ ∧ ⋯ ∧ α_q` of the coordinate `(0,1)`-forms `datumAlpha` has `(∅, J)`-component
`∏_{r < q} a_r(z)` when `J = firstMultiIdx hq` (`{1, …, q}`) and `0` for `J ≠ firstMultiIdx hq`. -/
theorem wedge01Tuple_datumAlpha_coeff (hq : q ≤ n) (r1 : ℝ) (w : Cn n) (σ : ℝ)
    (J : MultiIdx n q) (z : Cn n) :
    PQForm.coeff (wedge01Tuple fun r : Fin q => datumAlpha r1 w σ (Fin.castLE hq r)) default J z =
      if J = firstMultiIdx hq then
        ∏ r : Fin q, datumAlphaCoeff r1 w σ (Fin.castLE hq r) z
      else 0 := by
  change (Matrix.of fun r s : Fin q =>
      PQForm.coeff (datumAlpha r1 w σ (Fin.castLE hq r)) default
        (singletonMultiIdx (J.toTuple s)) z).det = _
  by_cases hJ : J = firstMultiIdx hq
  · subst hJ
    simp only [↓reduceIte, toTuple_firstMultiIdx]
    have hdiag : (Matrix.of fun r s : Fin q =>
        PQForm.coeff (datumAlpha r1 w σ (Fin.castLE hq r)) default
          (singletonMultiIdx (Fin.castLE hq s)) z) =
        Matrix.diagonal (fun r : Fin q => datumAlphaCoeff r1 w σ (Fin.castLE hq r) z) := by
      ext r s
      rw [Matrix.of_apply, datumAlpha_coeff, Matrix.diagonal_apply]
      by_cases hrs : r = s
      · subst hrs
        simp
      · have hne : singletonMultiIdx (Fin.castLE hq s) ≠ singletonMultiIdx (Fin.castLE hq r) := by
          intro heq
          exact hrs ((Fin.castLE_injective hq)
            (Finset.singleton_injective (congrArg Subtype.val heq)).symm)
        simp [hrs, hne]
    rw [hdiag, Matrix.det_diagonal]
  · simp only [hJ, ↓reduceIte]
    -- Since `|J| = q = |firstMultiIdx hq|` and `J ≠ firstMultiIdx hq`, `J.1` is not a subset:
    have hnot_sub : ¬ (J.1 ⊆ (firstMultiIdx hq).1) := by
      intro hsub
      apply hJ
      apply MultiIdx.ext
      exact Finset.eq_of_subset_of_card_le hsub (by rw [J.2, (firstMultiIdx hq).2])
    obtain ⟨x, hxJ, hxnot⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨s, rfl⟩ := (J.mem_iff_exists_toTuple x).mp hxJ
    apply Matrix.det_eq_zero_of_column_eq_zero s
    intro r
    rw [Matrix.of_apply, datumAlpha_coeff]
    have hne : singletonMultiIdx (J.toTuple s) ≠ singletonMultiIdx (Fin.castLE hq r) := by
      intro heq
      have hval := Finset.singleton_injective (congrArg Subtype.val heq)
      exact hxnot (hval ▸ (mem_firstMultiIdx_iff hq (Fin.castLE hq r)).mpr r.isLt)
    simp [hne]

end AlphaAndWedge

/-! ## 3. Primary node `datumF` (`c83:aux:W9-F-def`), `datumF0`, and `datumFProps` API -/

namespace familyStanding

variable {n p q : ℕ} (fs : familyStanding n p q)

/-- Scaled cutoff `η₀(s) = χ₀((s - r₁ / 2) / (r₁ / 2))` with `r₁ = fs.r1` (`c83:aux:W9-F-def`). -/
noncomputable def eta0 : ℝ → ℝ :=
  W9.eta0 fs.r1

/-- Fixed holomorphic multi-index `I₀ = (1, …, p)` (`c83:aux:W9-F-def`). -/
def I0 : MultiIdx n p :=
  firstMultiIdx fs.st.hp

/-- Fixed antiholomorphic multi-index `J₀ = (1, …, q)` (`c83:aux:W9-F-def`). -/
def J0 : MultiIdx n q :=
  firstMultiIdx fs.st.hq_le

/-- Coordinate cutoff `f_j(z) = η₀(‖z_j - w_{σ,j}‖ / σ)` (`1 ≤ j ≤ q`, `c83:aux:W9-F-def`). -/
noncomputable def cutoffFn (σ : ℝ) (j : Fin q) : Cn n → ℝ :=
  datumCutoffFn fs.r1 (fs.wSigma σ) σ (Fin.castLE fs.st.hq_le j)

/-- Scalar coefficient `a_j(z)` of `α_j = a_j(z) d z̄_j` (`1 ≤ j ≤ q`, `c83:aux:W9-F-def`). -/
noncomputable def alphaCoeff (σ : ℝ) (j : Fin q) : Cn n → ℂ :=
  datumAlphaCoeff fs.r1 (fs.wSigma σ) σ (Fin.castLE fs.st.hq_le j)

/-- Smooth `(0,1)`-form `α_j = (z_j - w_{σ,j})⁻¹ ∂̄ f_j` (`1 ≤ j ≤ q`, `c83:aux:W9-F-def`). -/
noncomputable def alphaForm (σ : ℝ) (j : Fin q) : PQForm n 0 1 :=
  datumAlpha fs.r1 (fs.wSigma σ) σ (Fin.castLE fs.st.hq_le j)

end familyStanding

/-- Raw `(0, q)`-datum `h · α₁ ∧ ⋯ ∧ α_q` parameterized directly by `(q, r₁, w, σ, h)` (`0` when
`q > n`). -/
noncomputable def datumF0Raw {n : ℕ} (q : ℕ) (r1 : ℝ) (w : Cn n) (σ : ℝ) (h : Cn n → ℂ) :
    PQForm n 0 q :=
  if hq : q ≤ n then
    fun z => h z • wedge01Tuple (fun j : Fin q => datumAlpha r1 w σ (Fin.castLE hq j)) z
  else 0

/-- Raw `(p, q)`-datum `dz_{I_0} ∧ (h · α₁ ∧ ⋯ ∧ α_q)` parameterized directly by
`(p, q, r₁, w, σ, h)` (`0` when `p > n` or `q > n`). -/
noncomputable def datumFRaw {n : ℕ} (p q : ℕ) (r1 : ℝ) (w : Cn n) (σ : ℝ) (h : Cn n → ℂ) :
    PQForm n p q :=
  if hp : p ≤ n then
    wedgeHolBasis (firstMultiIdx hp) (datumF0Raw q r1 w σ h)
  else 0

/-- Auxiliary `(0, q)`-datum `F_{σ,0} = h · α₁ ∧ ⋯ ∧ α_q` (`c83:aux:W9-F-def`,
`c83:aux:W9-stokes-cauchy` Steps 1, 4–5). -/
noncomputable def datumF0 {n p q : ℕ} (fs : familyStanding n p q) (σ : ℝ) (h : Cn n → ℂ) :
    PQForm n 0 q :=
  fun z => h z • wedge01Tuple (fs.alphaForm σ) z

/-- [c83:aux:W9-F-def] The `(p, q)` Cauchy datum `F_σ = dz_{I_0} ∧ F_{σ,0}` on `Ω`, where
`F_{σ,0} = h · α₁ ∧ ⋯ ∧ α_q`, `I₀ = (1, …, p)`, and `α_j = (z_j - w_{σ,j})⁻¹ ∂̄ f_j` with
`f_j(z) = η₀(‖z_j - w_{σ,j}‖ / σ)` (Definition 20.14). -/
noncomputable def datumF {n p q : ℕ} (fs : familyStanding n p q) (σ : ℝ) (h : Cn n → ℂ) :
    PQForm n p q :=
  wedgeHolBasis fs.I0 (datumF0 fs σ h)

section DatumFRawAPI

variable {n p q : ℕ}

theorem datumFRaw_coeff_of_le (hp : p ≤ n) (hq : q ≤ n) (r1 : ℝ) (w : Cn n) (σ : ℝ)
    (h : Cn n → ℂ) (I : MultiIdx n p) (J : MultiIdx n q) (z : Cn n) :
    PQForm.coeff (datumFRaw p q r1 w σ h) I J z =
      if I = firstMultiIdx hp ∧ J = firstMultiIdx hq then
        h z * ∏ j : Fin q, datumAlphaCoeff r1 w σ (Fin.castLE hq j) z
      else 0 := by
  simp only [datumFRaw, hp, ↓reduceDIte, wedgeHolBasis,
    datumF0Raw, hq, PQForm.coeff_apply]
  change (if I = firstMultiIdx hp then
      h z * PQForm.coeff (wedge01Tuple fun j : Fin q => datumAlpha r1 w σ (Fin.castLE hq j))
        default J z
    else 0) = _
  rw [wedge01Tuple_datumAlpha_coeff hq r1 w σ J z]
  by_cases hI : I = firstMultiIdx hp <;> by_cases hJ : J = firstMultiIdx hq <;>
    simp [hI, hJ]

/-- Pointwise Euclidean norm `‖datumFRaw p q r1 w σ h z‖ = ‖h z‖ * ∏_{j < q} ‖a_j(z)‖`
when `p ≤ n` and `q ≤ n` (`c83:aux:W9-F-lem` Step 5). -/
theorem norm_datumFRaw_of_le (hp : p ≤ n) (hq : q ≤ n) (r1 : ℝ) (w : Cn n) (σ : ℝ)
    (h : Cn n → ℂ) (z : Cn n) :
    ‖datumFRaw p q r1 w σ h z‖ =
      ‖h z‖ * ∏ j : Fin q, ‖datumAlphaCoeff r1 w σ (Fin.castLE hq j) z‖ := by
  have hsq : ‖datumFRaw p q r1 w σ h z‖ ^ 2 =
      (‖h z‖ * ∏ j : Fin q, ‖datumAlphaCoeff r1 w σ (Fin.castLE hq j) z‖) ^ 2 := by
    rw [FormFiber.norm_sq_eq]
    rw [Fintype.sum_eq_single (firstMultiIdx hp)]
    · rw [Fintype.sum_eq_single (firstMultiIdx hq)]
      · change ‖PQForm.coeff (datumFRaw p q r1 w σ h) (firstMultiIdx hp) (firstMultiIdx hq) z‖ ^ 2 = _
        rw [datumFRaw_coeff_of_le hp hq]
        simp [norm_prod]
      · intro J hJ
        change ‖PQForm.coeff (datumFRaw p q r1 w σ h) (firstMultiIdx hp) J z‖ ^ 2 = 0
        rw [datumFRaw_coeff_of_le hp hq]
        simp [hJ]
    · intro I hI
      refine Finset.sum_eq_zero fun J _ => ?_
      change ‖PQForm.coeff (datumFRaw p q r1 w σ h) I J z‖ ^ 2 = 0
      rw [datumFRaw_coeff_of_le hp hq]
      simp [hI]
  exact (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))).mp hsq

/-- Smoothness of `datumFRaw` on any set `U` where `h` is `C^∞` (`0 < r₁`). -/
theorem contDiffOn_datumFRaw {r1 : ℝ} (hr1 : 0 < r1) (w : Cn n) (σ : ℝ)
    {h : Cn n → ℂ} {U : Set (Cn n)} (hh : ContDiffOn ℝ ∞ h U) :
    ContDiffOn ℝ ∞ (datumFRaw p q r1 w σ h) U := by
  by_cases hp : p ≤ n
  · by_cases hq : q ≤ n
    · rw [PQForm.contDiffOn_iff_coeff]
      intro I J
      by_cases hIJ : I = firstMultiIdx hp ∧ J = firstMultiIdx hq
      · have hfn : PQForm.coeff (datumFRaw p q r1 w σ h) I J =
            fun z => h z * ∏ j : Fin q, datumAlphaCoeff r1 w σ (Fin.castLE hq j) z := by
          funext z
          rw [datumFRaw_coeff_of_le hp hq]
          simp [hIJ]
        rw [hfn]
        exact hh.mul (contDiffOn_prod fun j _ =>
          (contDiff_datumAlphaCoeff hr1 w σ (Fin.castLE hq j)).contDiffOn)
      · have hfn : PQForm.coeff (datumFRaw p q r1 w σ h) I J = 0 := by
          funext z
          rw [datumFRaw_coeff_of_le hp hq]
          simp [hIJ]
        rw [hfn]
        exact contDiffOn_const
    · have h0 : datumFRaw p q r1 w σ h = 0 := PQForm.eq_zero_of_lt_right (not_le.mp hq) _
      rw [h0]
      exact contDiffOn_const
  · have h0 : datumFRaw p q r1 w σ h = 0 := PQForm.eq_zero_of_lt_left (not_le.mp hp) _
    rw [h0]
    exact contDiffOn_const

/-- Holomorphy of `h` at `z` implies `dbarCoord (datumFRaw ...) z = 0` (`c83:aux:W9-F-lem`
Step 2). -/
theorem dbarCoord_datumFRaw_eq_zero {r1 : ℝ} (hr1 : 0 < r1) (w : Cn n) (σ : ℝ)
    {h : Cn n → ℂ} {z : Cn n} (hh : DifferentiableAt ℂ h z) :
    C87.dbarCoord (datumFRaw p q r1 w σ h) z = 0 := by
  by_cases hp : p ≤ n
  · by_cases hq : q ≤ n
    · apply FormFiber.ext
      intro I L
      simp only [FormFiber.coeff_zero]
      change koszulSign p *
        (∑ k ∈ L.1.attach,
          wedgeSign L.1 k.1 *
            dzbar k.1 (PQForm.coeff (datumFRaw p q r1 w σ h) I (MultiIdx.erase L k.1 k.2)) z) = 0
      have hsum : (∑ k ∈ L.1.attach,
          wedgeSign L.1 k.1 *
            dzbar k.1 (PQForm.coeff (datumFRaw p q r1 w σ h) I (MultiIdx.erase L k.1 k.2)) z) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hIJ : I = firstMultiIdx hp ∧ MultiIdx.erase L k.1 k.2 = firstMultiIdx hq
        · have hfn : PQForm.coeff (datumFRaw p q r1 w σ h) I (MultiIdx.erase L k.1 k.2) =
              fun z' => h z' * ∏ j : Fin q, datumAlphaCoeff r1 w σ (Fin.castLE hq j) z' := by
            funext z'
            rw [datumFRaw_coeff_of_le hp hq]
            simp [hIJ]
          rw [hfn]
          -- `L.1.erase k.1 = (firstMultiIdx hq).1`, so `k.1 ∉ (firstMultiIdx hq).1`, i.e. `k.1 ≥ q`:
          have hnot : k.1 ∉ (firstMultiIdx hq).1 := by
            rw [← hIJ.2]
            exact MultiIdx.notMem_erase L k.1 k.2
          let P : Cn n → ℂ := fun z' => ∏ j : Fin q, datumAlphaCoeff r1 w σ (Fin.castLE hq j) z'
          have hP_cd : ContDiffOn ℝ ∞ P Set.univ :=
            contDiffOn_prod fun j _ =>
              (contDiff_datumAlphaCoeff hr1 w σ (Fin.castLE hq j)).contDiffOn
          have hP_diff : DifferentiableAt ℝ P z :=
            (hP_cd.contDiffAt Filter.univ_mem).differentiableAt (by simp)
          have hP_dzb : dzbar k.1 P z = 0 := by
            refine dzbar_eq_zero_of_indep_coord (fun t => ?_) (fun t => ?_)
            · refine Finset.prod_congr rfl fun j _ => ?_
              have hne : k.1 ≠ Fin.castLE hq j := fun heq =>
                hnot (heq ▸ (mem_firstMultiIdx_iff hq (Fin.castLE hq j)).mpr j.isLt)
              by_cases hσ : 0 < σ
              · rw [datumAlphaCoeff_eq_radial hr1.ne' hσ, datumAlphaCoeff_eq_radial hr1.ne' hσ]
                have hc : (z + t • Cn.e k.1) (Fin.castLE hq j) = z (Fin.castLE hq j) := by
                  simp [Cn.e, hne.symm]
                rw [hc]
              · rw [datumAlphaCoeff_of_nonpos_σ hr1.le (not_lt.mp hσ),
                  datumAlphaCoeff_of_nonpos_σ hr1.le (not_lt.mp hσ)]
            · refine Finset.prod_congr rfl fun j _ => ?_
              have hne : k.1 ≠ Fin.castLE hq j := fun heq =>
                hnot (heq ▸ (mem_firstMultiIdx_iff hq (Fin.castLE hq j)).mpr j.isLt)
              by_cases hσ : 0 < σ
              · rw [datumAlphaCoeff_eq_radial hr1.ne' hσ, datumAlphaCoeff_eq_radial hr1.ne' hσ]
                have hc : (z + t • (Complex.I • Cn.e k.1)) (Fin.castLE hq j) =
                    z (Fin.castLE hq j) := by
                  simp [Cn.e, hne.symm]
                rw [hc]
              · rw [datumAlphaCoeff_of_nonpos_σ hr1.le (not_lt.mp hσ),
                  datumAlphaCoeff_of_nonpos_σ hr1.le (not_lt.mp hσ)]
          change wedgeSign L.1 k.1 * dzbar k.1 (fun z' => h z' * P z') z = 0
          rw [dzbar_mul (hh.restrictScalars ℝ) hP_diff, dzbar_of_differentiableAt_complex hh,
            hP_dzb, zero_mul, mul_zero, add_zero, mul_zero]
        · have hfn : PQForm.coeff (datumFRaw p q r1 w σ h) I (MultiIdx.erase L k.1 k.2) =
              fun _ => 0 := by
            funext z'
            rw [datumFRaw_coeff_of_le hp hq]
            simp [hIJ]
          rw [hfn, dzbar, dzbarDir_const, mul_zero]
      rw [hsum, mul_zero]
    · have h0 : datumFRaw p q r1 w σ h = 0 := PQForm.eq_zero_of_lt_right (not_le.mp hq) _
      rw [h0, C87.dbarCoord_zero]
      rfl
  · have h0 : datumFRaw p q r1 w σ h = 0 := PQForm.eq_zero_of_lt_left (not_le.mp hp) _
    rw [h0, C87.dbarCoord_zero]
    rfl

/-- Support vanishing: for `1 ≤ q ≤ n`, `0 < r₁`, `0 < σ`, if
`√q r₁ σ ≤ ‖projPrime q z - projPrime q w‖`, then `datumFRaw p q r1 w σ h z = 0`
(`c83:aux:W9-F-lem` Step 3). -/
theorem datumFRaw_eq_zero_of_norm_prime_ge (hq1 : 1 ≤ q) (hq : q ≤ n)
    {r1 σ : ℝ} (hr1 : 0 < r1) (hσ : 0 < σ) (w : Cn n) (h : Cn n → ℂ) {z : Cn n}
    (hz : Real.sqrt (q : ℝ) * r1 * σ ≤ ‖projPrime q z - projPrime q w‖) :
    datumFRaw p q r1 w σ h z = 0 := by
  by_cases hp : p ≤ n
  · -- Some `j : Fin q` must have `r1 * σ ≤ ‖z_j - w_j‖`, otherwise `‖z' - w'‖² < q (r1 σ)²`:
    have hex_j : ∃ j : Fin q, r1 * σ ≤ ‖z (Fin.castLE hq j) - w (Fin.castLE hq j)‖ := by
      by_contra hall_not
      have hall : ∀ j : Fin q, ‖z (Fin.castLE hq j) - w (Fin.castLE hq j)‖ < r1 * σ :=
        fun j => lt_of_not_ge fun hj => hall_not ⟨j, hj⟩
      have hsum_lt : (∑ j : Fin q, ‖z (Fin.castLE hq j) - w (Fin.castLE hq j)‖ ^ 2) <
          (q : ℝ) * (r1 * σ) ^ 2 := by
        let j0 : Fin q := ⟨0, hq1⟩
        have hj0_lt : ‖z (Fin.castLE hq j0) - w (Fin.castLE hq j0)‖ ^ 2 < (r1 * σ) ^ 2 := by
          have hlt0 := hall j0
          have hnn0 := norm_nonneg (z (Fin.castLE hq j0) - w (Fin.castLE hq j0))
          nlinarith
        have herase_le :
            (Finset.univ.erase j0).sum (fun j : Fin q =>
              ‖z (Fin.castLE hq j) - w (Fin.castLE hq j)‖ ^ 2) ≤
            (Finset.univ.erase j0).sum (fun _ : Fin q => (r1 * σ) ^ 2) :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hall j).le 2
        have hsplit1 := (Finset.add_sum_erase Finset.univ
          (fun j : Fin q => ‖z (Fin.castLE hq j) - w (Fin.castLE hq j)‖ ^ 2)
          (Finset.mem_univ j0)).symm
        have hsplit2 := (Finset.add_sum_erase Finset.univ
          (fun _ : Fin q => (r1 * σ) ^ 2) (Finset.mem_univ j0)).symm
        have hconst : (∑ _ : Fin q, (r1 * σ) ^ 2) = (q : ℝ) * (r1 * σ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
      have hnorm_sq : ‖projPrime q z - projPrime q w‖ ^ 2 =
          ∑ j : Fin q, ‖z (Fin.castLE hq j) - w (Fin.castLE hq j)‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [projPrime_apply_of_le hq]
      have hlhs_sq : (Real.sqrt (q : ℝ) * r1 * σ) ^ 2 = (q : ℝ) * (r1 * σ) ^ 2 := by
        calc (Real.sqrt (q : ℝ) * r1 * σ) ^ 2
            = Real.sqrt (q : ℝ) ^ 2 * (r1 * σ) ^ 2 := by ring
          _ = (q : ℝ) * (r1 * σ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg q)]
      have hge_sq : (Real.sqrt (q : ℝ) * r1 * σ) ^ 2 ≤ ‖projPrime q z - projPrime q w‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hz 2
      linarith
    obtain ⟨j₀, hj₀⟩ := hex_j
    apply FormFiber.ext
    intro I J
    change PQForm.coeff (datumFRaw p q r1 w σ h) I J z = 0
    rw [datumFRaw_coeff_of_le hp hq]
    split_ifs
    · rw [Finset.prod_eq_zero (Finset.mem_univ j₀)
        (datumAlphaCoeff_eq_zero_of_ge hr1 hσ w (Fin.castLE hq j₀) hj₀), mul_zero]
    · rfl
  · exact congrFun (PQForm.eq_zero_of_lt_left (not_le.mp hp) _) z

/-- Pointwise Euclidean norm bound `‖datumFRaw ... z‖ ≤ ‖h z‖ * (2 C_χ / (r₁² σ²))^q`
(`c83:aux:W9-F-lem` Step 5). -/
theorem norm_datumFRaw_le {r1 σ : ℝ} (hr1 : 0 < r1) (hσ : 0 < σ)
    (w : Cn n) (h : Cn n → ℂ) (z : Cn n) :
    ‖datumFRaw p q r1 w σ h z‖ ≤ ‖h z‖ * (2 * constCChi / (r1 ^ 2 * σ ^ 2)) ^ q := by
  by_cases hp : p ≤ n
  · by_cases hq : q ≤ n
    · rw [norm_datumFRaw_of_le hp hq]
      have hprod : (∏ j : Fin q, ‖datumAlphaCoeff r1 w σ (Fin.castLE hq j) z‖) ≤
          (2 * constCChi / (r1 ^ 2 * σ ^ 2)) ^ q := by
        calc (∏ j : Fin q, ‖datumAlphaCoeff r1 w σ (Fin.castLE hq j) z‖)
            ≤ ∏ _ : Fin q, (2 * constCChi / (r1 ^ 2 * σ ^ 2)) :=
              Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ =>
                norm_datumAlphaCoeff_le hr1 hσ w (Fin.castLE hq j) z
          _ = (2 * constCChi / (r1 ^ 2 * σ ^ 2)) ^ q := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left hprod (norm_nonneg (h z))
    · have h0 : datumFRaw p q r1 w σ h = 0 := PQForm.eq_zero_of_lt_right (not_le.mp hq) _
      rw [h0, Pi.zero_apply, norm_zero]
      have := constCChi_pos
      positivity
  · have h0 : datumFRaw p q r1 w σ h = 0 := PQForm.eq_zero_of_lt_left (not_le.mp hp) _
    rw [h0, Pi.zero_apply, norm_zero]
    have := constCChi_pos
    positivity

end DatumFRawAPI

section DatumFAPI

variable {n p q : ℕ} (fs : familyStanding n p q)

theorem datumF0_eq_datumF0Raw (σ : ℝ) (h : Cn n → ℂ) :
    datumF0 fs σ h = datumF0Raw q fs.r1 (fs.wSigma σ) σ h := by
  simp only [datumF0Raw, fs.st.hq_le, ↓reduceDIte]
  rfl

theorem datumF_eq_datumFRaw (σ : ℝ) (h : Cn n → ℂ) :
    datumF fs σ h = datumFRaw p q fs.r1 (fs.wSigma σ) σ h := by
  simp [datumF, datumFRaw, fs.st.hp, familyStanding.I0, datumF0_eq_datumF0Raw]

theorem datumF0_coeff (σ : ℝ) (h : Cn n → ℂ) (J : MultiIdx n q) (z : Cn n) :
    PQForm.coeff (datumF0 fs σ h) default J z =
      if J = fs.J0 then h z * ∏ j : Fin q, fs.alphaCoeff σ j z else 0 := by
  change h z * PQForm.coeff (wedge01Tuple (fs.alphaForm σ)) default J z = _
  rw [show fs.alphaForm σ = fun j : Fin q => datumAlpha fs.r1 (fs.wSigma σ) σ
    (Fin.castLE fs.st.hq_le j) from rfl]
  rw [wedge01Tuple_datumAlpha_coeff fs.st.hq_le]
  unfold familyStanding.J0 familyStanding.alphaCoeff
  split_ifs <;> simp

theorem datumF_coeff (σ : ℝ) (h : Cn n → ℂ) (I : MultiIdx n p) (J : MultiIdx n q) (z : Cn n) :
    PQForm.coeff (datumF fs σ h) I J z =
      if I = fs.I0 ∧ J = fs.J0 then h z * ∏ j : Fin q, fs.alphaCoeff σ j z else 0 := by
  rw [datumF_eq_datumFRaw]
  exact datumFRaw_coeff_of_le fs.st.hp fs.st.hq_le fs.r1 (fs.wSigma σ) σ h I J z

theorem norm_datumF (σ : ℝ) (h : Cn n → ℂ) (z : Cn n) :
    ‖datumF fs σ h z‖ = ‖h z‖ * ∏ j : Fin q, ‖fs.alphaCoeff σ j z‖ := by
  rw [datumF_eq_datumFRaw]
  exact norm_datumFRaw_of_le fs.st.hp fs.st.hq_le fs.r1 (fs.wSigma σ) σ h z

/-- `datumF fs σ h` is `C^∞` on any set `U` where `h` is `C^∞` (`c83:aux:W9-F-lem`). -/
theorem contDiffOn_datumF (σ : ℝ) {h : Cn n → ℂ} {U : Set (Cn n)} (hh : ContDiffOn ℝ ∞ h U) :
    ContDiffOn ℝ ∞ (datumF fs σ h) U := by
  rw [datumF_eq_datumFRaw]
  exact contDiffOn_datumFRaw fs.r1_pos (fs.wSigma σ) σ hh

/-- When `h` is holomorphic on an open set `U` (in particular `U = fs.st.S.Ω`),
`datumF fs σ h` is `C^∞` on `U` (`c83:aux:W9-F-lem`). -/
theorem contDiffOn_datumF_of_holo (σ : ℝ) {h : Cn n → ℂ} {U : Set (Cn n)}
    (hU : IsOpen U) (hh : DifferentiableOn ℂ h U) :
    ContDiffOn ℝ ∞ (datumF fs σ h) U :=
  contDiffOn_datumF fs σ (hh.contDiffOn_real hU le_rfl)

/-- Pointwise `∂̄ F_σ = 0` on `Ω` whenever `h ∈ 𝒪(Ω)` (`c83:aux:W9-F-lem`). -/
theorem dbar_datumF_eq_zero_on_Ω (σ : ℝ) {h : Cn n → ℂ}
    (hh : DifferentiableOn ℂ h fs.st.S.Ω) {z : Cn n} (hz : z ∈ fs.st.S.Ω) :
    fs.st.S.dbar (datumF fs σ h) z = 0 := by
  rw [fs.st.S.dbar_eq_dbarCoord_of_mem_open _ hz, datumF_eq_datumFRaw]
  exact dbarCoord_datumFRaw_eq_zero fs.r1_pos (fs.wSigma σ) σ
    (hh.differentiableAt (fs.st.S.isOpen_Ω.mem_nhds hz))

/-- `F_σ(z) = 0` whenever `c' σ ≤ ‖z' - w'_σ‖` (`0 < σ`, `c83:aux:W9-F-lem`). -/
theorem datumF_eq_zero_of_norm_prime_ge {σ : ℝ} (hσ : 0 < σ) (h : Cn n → ℂ) {z : Cn n}
    (hz : fs.cPrime * σ ≤ ‖projPrime q z - fs.wPrime σ‖) :
    datumF fs σ h z = 0 := by
  rw [datumF_eq_datumFRaw]
  apply datumFRaw_eq_zero_of_norm_prime_ge fs.st.hq_pos fs.st.hq_le fs.r1_pos hσ
  rw [familyStanding.r1, sqrt_mul_constR1 fs.st.hq_pos fs.cPrime, ← familyStanding.wPrime]
  exact hz

/-- `F_σ = 0` on the outer shell `S_σ` (`0 < σ`, `c83:aux:W9-F-lem`, `c83:aux:W9-amp`). -/
theorem datumF_eq_zero_on_shellS {σ : ℝ} (hσ : 0 < σ) (h : Cn n → ℂ) {z : Cn n}
    (hz : z ∈ fs.shellS σ) :
    datumF fs σ h z = 0 := by
  have hc'σ : 0 < fs.cPrime * σ := mul_pos fs.cPrime_pos hσ
  have hgt : (3 / 2 : ℝ) * fs.cPrime * σ < ‖projPrime q z - fs.wPrime σ‖ := hz.1
  exact datumF_eq_zero_of_norm_prime_ge fs hσ h (by linarith)

/-- Pointwise Euclidean norm bound `‖F_σ(z)‖ ≤ ‖h(z)‖ * (2 C_χ / (r₁² σ²))^q` (`0 < σ`,
`c83:aux:W9-F-lem` Step 5). -/
theorem norm_datumF_le {σ : ℝ} (hσ : 0 < σ) (h : Cn n → ℂ) (z : Cn n) :
    ‖datumF fs σ h z‖ ≤ ‖h z‖ * (2 * constCChi / (fs.r1 ^ 2 * σ ^ 2)) ^ q := by
  rw [datumF_eq_datumFRaw]
  exact norm_datumFRaw_le fs.r1_pos hσ (fs.wSigma σ) h z

@[simp] theorem datumF0_zero_h (σ : ℝ) : datumF0 fs σ 0 = 0 := by
  funext z
  simp [datumF0]

@[simp] theorem datumF_zero_h (σ : ℝ) : datumF fs σ 0 = 0 := by
  apply PQForm.ext
  intro I J
  funext z
  rw [datumF_coeff]
  split_ifs <;> simp

/-- Degenerate scale `σ ≤ 0` gives `datumF fs σ h = 0`. -/
theorem datumF_of_nonpos_σ {σ : ℝ} (hσ : σ ≤ 0) (h : Cn n → ℂ) :
    datumF fs σ h = 0 := by
  have hq_pos : 1 ≤ q := fs.st.hq_pos
  let j₀ : Fin q := ⟨0, hq_pos⟩
  apply PQForm.ext
  intro I J
  funext z
  rw [datumF_coeff]
  split_ifs
  · have ha0 : fs.alphaCoeff σ j₀ z = 0 :=
      datumAlphaCoeff_of_nonpos_σ fs.r1_pos.le hσ (fs.wSigma σ) (Fin.castLE fs.st.hq_le j₀) z
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) ha0, mul_zero]
    rfl
  · rfl

end DatumFAPI

end Catlin.C83.W9
