import Catlin.Standard.FourierSobolev.W9KohnNirenberg
import Catlin.Cited.W9Gagliardo
import Catlin.Standard.FourierSobolev.KN.LocalBootstrap

/-!
# Catlin.Cited.W9KohnNirenberg

Foundational result `found:W9-kohn-nirenberg` (Chapter W9 Foundations; Kohn–Nirenberg 1965, CPAM
**18**, 443–492; Folland–Kohn, *The Neumann Problem for the Cauchy–Riemann Complex*, Ch. II;
Chen–Shaw, Theorem 5.2.6; Straube, Theorem 3.1):

* `Catlin.Cited.w9KohnNirenberg` (`[found:W9-kohn-nirenberg]`): Pseudolocal elliptic/subelliptic
  estimate for `∂̄`-Neumann: on any `Setting n` with `SubellipticOnOpen S sys U p q ε C`, for any
  `W ∈ DomQ S p q` solving `Q₁(W, ϕ) = ⟨α, ϕ⟩_g` for all `ϕ ∈ DomQ S p q` (where `α ∈ L²_g`),
  if `ζ, ζ₁ ∈ C_c^∞(U)` satisfy `ζ₁ ≡ 1` on `supp ζ` and `ζ₁ α ∈ H^s(Ω)` for `s ≥ 0`, then
  `ζ W ∈ H^{s + 2ε}(Ω)` (componentwise restriction Sobolev space `MemHsFormOn S.Ω (s + 2 * ε)`).
* Downstream `0`-`sorry` adapters for `c83:aux:W9-qualitative`
  (`Catlin.C83.W9.qualitativeRegularity`) and `found:W9-sobolev-embedding`:
  - `w9KohnNirenberg_real`: real-valued cutoff adapter;
  - `w9KohnNirenberg_of_subellipticOn`: restriction from `SubellipticOn S sys V` to open `U ⊆ V`;
  - `w9KohnNirenberg_of_dbarClosed_dbarStar`: variational `Q₁` adapter from `IsWeakDbar S W 0`,
    `IsDbarStar S W v`, and `⟨v, ∂̄*_g ϕ⟩_g = ⟨F, ϕ⟩_g`;
  - `w9KohnNirenberg_iterated` & `w9KohnNirenberg_iterated_of_F_zero`: finite cutoff-chain
    Sobolev bootstrap from `L²` to `H^{2 l ε}(Ω)` (specifically when `F = 0` on `U ∩ Ω`);
  - `w9KohnNirenberg_memHsOn_tangentialSpace`, `w9KohnNirenberg_hasSmoothBoundary_tangentialSpace`,
    `w9KohnNirenberg_subset_ball_tangentialSpace`, and `w9KohnNirenberg_memHs_iff_c87_sobolevNormSqFn`:
    real-coordinate and `Catlin.C87.sobolevNormSqFn` bridges for `found:W9-sobolev-embedding`.

Status: `w9KohnNirenberg` is a theorem, proved via
`Catlin.Standard.FourierSobolev.KN.LocalBootstrap.kohn_nirenberg_full` (`rm-w9KohnNirenberg`).
-/

set_option autoImplicit false

open MeasureTheory FourierTransform Catlin
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace Topology
open Catlin.Standard.FourierSobolev.W9KohnNirenberg

namespace Catlin.Cited

/-- [found:W9-kohn-nirenberg] Kohn–Nirenberg pseudolocal estimate (`SubellipticOnOpen S sys U p q ε C`):
let `α ∈ L²_g(Ω)` (`MemL2Form S α`) and let `W ∈ Dom(∂̄) ∩ Dom(∂̄*_g)` (`DomQ S p q`) solve the
variational `∂̄`-Neumann equation `Q₁(W, ϕ) = ⟨α, ϕ⟩_g` for all `ϕ ∈ DomQ S p q`. If `U` is an open
set on which the subelliptic estimate of order `ε > 0` holds, and `ζ, ζ₁ ∈ C_c^∞(U; ℂ)` satisfy
`ζ₁ = 1` on `supp ζ`, then for every `s ≥ 0` with `ζ₁ α ∈ H^s(Ω)` (`MemHsFormOn S.Ω s`), we have
`ζ W ∈ H^{s + 2ε}(Ω)` (`MemHsFormOn S.Ω (s + 2 * ε)`). -/
theorem w9KohnNirenberg {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} {ε C : ℝ}
    (hsub : C83.W9.SubellipticOnOpen S sys U p q ε C)
    {α W : PQForm n p q}
    (hα : C83.W9.MemL2Form S α)
    (hW : W ∈ C83.W9.DomQ S p q)
    (hQ1 : ∀ ϕ ∈ C83.W9.DomQ S p q, S.Q1 W ϕ = S.l2Inner α ϕ)
    {ζ ζ₁ : Cn n → ℂ}
    (hζ : C87.IsTestFnOn U ζ)
    (hζ₁ : C87.IsTestFnOn U ζ₁)
    (hζ_eq : ∀ z ∈ tsupport ζ, ζ₁ z = 1)
    {s : ℝ} (hs : 0 ≤ s)
    (hα_hs : MemHsFormOn S.Ω s (fun z => ζ₁ z • α z)) :
    MemHsFormOn S.Ω (s + 2 * ε) (fun z => ζ z • W z) :=
  Catlin.Standard.FourierSobolev.KN.LocalBootstrap.kohn_nirenberg_full
    S sys hsub hα hW hQ1 hζ hζ₁ hζ_eq hs hα_hs

/-! ### Downstream Adapters (`c83:aux:W9-qualitative` and `found:W9-sobolev-embedding`) -/

/-- Real-valued cutoff adapter for `w9KohnNirenberg`. -/
theorem w9KohnNirenberg_real {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} {ε C : ℝ}
    (hsub : C83.W9.SubellipticOnOpen S sys U p q ε C)
    {α W : PQForm n p q}
    (hα : C83.W9.MemL2Form S α)
    (hW : W ∈ C83.W9.DomQ S p q)
    (hQ1 : ∀ ϕ ∈ C83.W9.DomQ S p q, S.Q1 W ϕ = S.l2Inner α ϕ)
    {ζ ζ₁ : Cn n → ℝ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cs : HasCompactSupport ζ) (hζ_sub : tsupport ζ ⊆ U)
    (hζ₁_cd : ContDiff ℝ ∞ ζ₁) (hζ₁_cs : HasCompactSupport ζ₁) (hζ₁_sub : tsupport ζ₁ ⊆ U)
    (hζ_eq : ∀ z ∈ tsupport ζ, ζ₁ z = 1)
    {s : ℝ} (hs : 0 ≤ s)
    (hα_hs : MemHsFormOn S.Ω s (fun z => (ζ₁ z : ℂ) • α z)) :
    MemHsFormOn S.Ω (s + 2 * ε) (fun z => (ζ z : ℂ) • W z) := by
  let ζc : Cn n → ℂ := fun z => (ζ z : ℂ)
  let ζ₁c : Cn n → ℂ := fun z => (ζ₁ z : ℂ)
  have hsupp_eq : Function.support ζc = Function.support ζ := by
    ext z
    simp [ζc]
  have hsupp₁_eq : Function.support ζ₁c = Function.support ζ₁ := by
    ext z
    simp [ζ₁c]
  have hζc : C87.IsTestFnOn U ζc := by
    refine ⟨Complex.ofRealCLM.contDiff.comp hζ_cd, ?_, ?_⟩
    · simpa [HasCompactSupport, tsupport, hsupp_eq] using hζ_cs
    · simpa [tsupport, hsupp_eq] using hζ_sub
  have hζ₁c : C87.IsTestFnOn U ζ₁c := by
    refine ⟨Complex.ofRealCLM.contDiff.comp hζ₁_cd, ?_, ?_⟩
    · simpa [HasCompactSupport, tsupport, hsupp₁_eq] using hζ₁_cs
    · simpa [tsupport, hsupp₁_eq] using hζ₁_sub
  have hζc_eq : ∀ z ∈ tsupport ζc, ζ₁c z = 1 := by
    intro z hz
    have hz' : z ∈ tsupport ζ := by simpa [tsupport, hsupp_eq] using hz
    simp [ζ₁c, hζ_eq z hz']
  exact w9KohnNirenberg S sys hsub hα hW hQ1 hζc hζ₁c hζc_eq hs hα_hs

/-- Open-subset specialization from `SubellipticOn S sys V p q ε C` to any open `U ⊆ V`. -/
theorem w9KohnNirenberg_of_subellipticOn {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {V U : Set (Cn n)} {ε C : ℝ}
    (hsub : C83.W9.SubellipticOn S sys V p q ε C)
    (hU_open : IsOpen U) (hUV : U ⊆ V)
    {α W : PQForm n p q}
    (hα : C83.W9.MemL2Form S α)
    (hW : W ∈ C83.W9.DomQ S p q)
    (hQ1 : ∀ ϕ ∈ C83.W9.DomQ S p q, S.Q1 W ϕ = S.l2Inner α ϕ)
    {ζ ζ₁ : Cn n → ℂ}
    (hζ : C87.IsTestFnOn U ζ)
    (hζ₁ : C87.IsTestFnOn U ζ₁)
    (hζ_eq : ∀ z ∈ tsupport ζ, ζ₁ z = 1)
    {s : ℝ} (hs : 0 ≤ s)
    (hα_hs : MemHsFormOn S.Ω s (fun z => ζ₁ z • α z)) :
    MemHsFormOn S.Ω (s + 2 * ε) (fun z => ζ z • W z) :=
  w9KohnNirenberg S sys (hsub.2.mono_open hU_open hUV) hα hW hQ1 hζ hζ₁ hζ_eq hs hα_hs

/-- Variational `Q₁` adapter for `c83:aux:W9-qualitative` (`Catlin.C83.W9.qualitativeRegularity`):
combines `hW_closed : IsWeakDbar S W 0`, `hW_star : IsDbarStar S W v`, and
`hvar : ∀ ϕ ∈ DomQ S p q, S.l2Inner v (S.dbarStar ϕ) = S.l2Inner F ϕ` into `S.Q1 W ϕ = S.l2Inner (F + W) ϕ`
and applies `w9KohnNirenberg` with `α = F + W`. -/
theorem w9KohnNirenberg_of_dbarClosed_dbarStar {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} {ε C : ℝ}
    (hsub : C83.W9.SubellipticOnOpen S sys U p q ε C)
    {F W : PQForm n p q} {v : PQForm n p (q - 1)}
    (hF : C83.W9.MemL2Form S F)
    (hW_closed : C83.W9.IsWeakDbar S W 0)
    (hW_star : C83.W9.IsDbarStar S W v)
    (hvar : ∀ ϕ ∈ C83.W9.DomQ S p q, S.l2Inner v (S.dbarStar ϕ) = S.l2Inner F ϕ)
    {ζ ζ₁ : Cn n → ℂ}
    (hζ : C87.IsTestFnOn U ζ)
    (hζ₁ : C87.IsTestFnOn U ζ₁)
    (hζ_eq : ∀ z ∈ tsupport ζ, ζ₁ z = 1)
    {s : ℝ} (hs : 0 ≤ s)
    (hF_hs : MemHsFormOn S.Ω s (fun z => ζ₁ z • F z))
    (hW_hs : MemHsFormOn S.Ω s (fun z => ζ₁ z • W z)) :
    MemHsFormOn S.Ω (s + 2 * ε) (fun z => ζ z • W z) := by
  obtain ⟨hW_dom, hFW_l2, hQ1⟩ :=
    q1_eq_l2Inner_of_dbarClosed_dbarStar hF hW_closed hW_star hvar
  have hFW_hs : MemHsFormOn S.Ω s (fun z => ζ₁ z • (F + W) z) := by
    have heq : (fun z => ζ₁ z • (F + W) z) = (fun z => ζ₁ z • F z) + (fun z => ζ₁ z • W z) := by
      funext z
      simp [smul_add]
    rw [heq]
    exact memHsFormOn_add hF_hs hW_hs
  exact w9KohnNirenberg S sys hsub hFW_l2 hW_dom hQ1 hζ hζ₁ hζ_eq hs hFW_hs

private lemma memHsFormOn_zero_fn {n p q : ℕ} (Ω : Set (Cn n)) (s : ℝ) :
    MemHsFormOn Ω s (0 : PQForm n p q) := by
  intro I J
  refine ⟨0, ?_, Filter.EventuallyEq.rfl⟩
  rw [memHs_iff]
  have h0 : MemLp (0 : Cn n → ℂ) 2 (volume : Measure (Cn n)) := MemLp.zero
  refine ⟨h0, ?_⟩
  have h_ae : (fun ξ : Cn n => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
      ‖((Lp.fourierTransformₗᵢ (Cn n) ℂ (h0.toLp 0) : Lp ℂ 2 volume) : Cn n → ℂ) ξ‖ₑ ^ 2)
      =ᵐ[volume] 0 := by
    have hto : h0.toLp 0 = 0 := MemLp.toLp_zero h0
    rw [hto, map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Cn n))] with ξ hξ
    rw [hξ]
    simp
  rw [lintegral_congr_ae h_ae]
  simp only [Pi.zero_apply, lintegral_zero]
  exact ENNReal.zero_lt_top

/-- Iterated Kohn–Nirenberg bootstrap along a nested cutoff chain `ζ 0, …, ζ l₀ ∈ C_c^∞(U; ℂ)`
with `ζ l ≡ 1` on `supp (ζ (l + 1))`. Given `ζ l • F ∈ H^{2 l ε}(Ω)` for `l ≤ l₀`, we obtain
`ζ l • W ∈ H^{2 l ε}(Ω)` for all `l ≤ l₀`. -/
theorem w9KohnNirenberg_iterated {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} {ε C : ℝ}
    (hsub : C83.W9.SubellipticOnOpen S sys U p q ε C)
    {F W : PQForm n p q} {v : PQForm n p (q - 1)}
    (hF : C83.W9.MemL2Form S F)
    (hW_closed : C83.W9.IsWeakDbar S W 0)
    (hW_star : C83.W9.IsDbarStar S W v)
    (hvar : ∀ ϕ ∈ C83.W9.DomQ S p q, S.l2Inner v (S.dbarStar ϕ) = S.l2Inner F ϕ)
    (l₀ : ℕ) (ζ : ℕ → Cn n → ℂ)
    (hζ : ∀ l ≤ l₀, C87.IsTestFnOn U (ζ l))
    (hζ_eq : ∀ l < l₀, ∀ z ∈ tsupport (ζ (l + 1)), ζ l z = 1)
    (hF_hs : ∀ l ≤ l₀, MemHsFormOn S.Ω (2 * (l : ℝ) * ε) (fun z => ζ l z • F z)) :
    ∀ l ≤ l₀, MemHsFormOn S.Ω (2 * (l : ℝ) * ε) (fun z => ζ l z • W z) := by
  intro l
  induction l with
  | zero =>
    intro hl0
    have h0 : C87.IsTestFnOn U (ζ 0) := hζ 0 hl0
    have hζW_l2 : C83.W9.MemL2Form S (fun z => ζ 0 z • W z) :=
      memL2Form_smul_continuousOn h0.1.continuous.continuousOn hW_closed.1
    simpa only [Nat.cast_zero, mul_zero, zero_mul] using
      memHsFormOn_zero_of_memL2Form S hζW_l2
  | succ m ih =>
    intro hm1
    have hm_le : m ≤ l₀ := Nat.le_of_succ_le hm1
    have hih := ih hm_le
    have hε : 0 ≤ ε := hsub.2.2.2.1.le
    have hs_nn : 0 ≤ 2 * (m : ℝ) * ε := by positivity
    have hstep := w9KohnNirenberg_of_dbarClosed_dbarStar S sys hsub hF hW_closed hW_star hvar
      (hζ (m + 1) hm1) (hζ m hm_le) (hζ_eq m (Nat.lt_of_succ_le hm1)) hs_nn (hF_hs m hm_le) hih
    have hcast : 2 * ((m + 1 : ℕ) : ℝ) * ε = 2 * (m : ℝ) * ε + 2 * ε := by
      push_cast
      ring
    rwa [hcast]

/-- Special case of `w9KohnNirenberg_iterated` when `F = 0` on `U ∩ S.Ω`, automatically
discharging `ζ l • F ∈ H^{2 l ε}(Ω)` (`c83:aux:W9-qualitative`). -/
theorem w9KohnNirenberg_iterated_of_F_zero {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} {ε C : ℝ}
    (hsub : C83.W9.SubellipticOnOpen S sys U p q ε C)
    {F W : PQForm n p q} {v : PQForm n p (q - 1)}
    (hF : C83.W9.MemL2Form S F)
    (hF_zero : ∀ z ∈ U ∩ S.Ω, F z = 0)
    (hW_closed : C83.W9.IsWeakDbar S W 0)
    (hW_star : C83.W9.IsDbarStar S W v)
    (hvar : ∀ ϕ ∈ C83.W9.DomQ S p q, S.l2Inner v (S.dbarStar ϕ) = S.l2Inner F ϕ)
    (l₀ : ℕ) (ζ : ℕ → Cn n → ℂ)
    (hζ : ∀ l ≤ l₀, C87.IsTestFnOn U (ζ l))
    (hζ_eq : ∀ l < l₀, ∀ z ∈ tsupport (ζ (l + 1)), ζ l z = 1) :
    ∀ l ≤ l₀, MemHsFormOn S.Ω (2 * (l : ℝ) * ε) (fun z => ζ l z • W z) := by
  refine w9KohnNirenberg_iterated S sys hsub hF hW_closed hW_star hvar l₀ ζ hζ hζ_eq ?_
  intro l hl I J
  have hzero_ae : (fun z => PQForm.coeff (fun w => ζ l w • F w) I J z) =ᵐ[volume.restrict S.Ω]
      PQForm.coeff (0 : PQForm n p q) I J := by
    rw [Filter.EventuallyEq, ae_restrict_iff' S.isOpen_Ω.measurableSet]
    filter_upwards with z hzΩ
    change ζ l z * PQForm.coeff F I J z = 0
    by_cases hzU : z ∈ U
    · simp [hF_zero z ⟨hzU, hzΩ⟩, PQForm.coeff]
    · have hnot : z ∉ tsupport (ζ l) := fun hm => hzU ((hζ l hl).2.2 hm)
      simp [image_eq_zero_of_notMem_tsupport hnot]
  exact (memHsOn_congr_ae hzero_ae).mpr (memHsFormOn_zero_fn S.Ω (2 * (l : ℝ) * ε) I J)

/-! ### Real-Coordinate & `Catlin.C87.sobolevNormSqFn` Bridges (`found:W9-sobolev-embedding`) -/

/-- Transfers `MemHsFormOn S.Ω s u` on `ℂⁿ` to `MemHsOn ((cnRealEquiv n) '' S.Ω) s` on
`C87.TangentialSpace (2 * n) = EuclideanSpace ℝ (Fin (2 * n))`. -/
theorem w9KohnNirenberg_memHsOn_tangentialSpace {n p q : ℕ} (S : C83.W9.Setting n)
    {s : ℝ} {u : PQForm n p q} (hu : MemHsFormOn S.Ω s u) :
    ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      MemHsOn ((cnRealEquiv n) '' S.Ω) s (fun x => PQForm.coeff u I J ((cnRealEquiv n).symm x)) := by
  intro I J
  refine (memHsOn_comp_linearIsometryEquiv (cnRealEquiv n) S.isOpen_Ω.measurableSet s
    (fun x => PQForm.coeff u I J ((cnRealEquiv n).symm x))).mp ?_
  have heq : (fun x => PQForm.coeff u I J ((cnRealEquiv n).symm x)) ∘ (cnRealEquiv n) =
      PQForm.coeff u I J := by
    funext z
    simp
  rw [heq]
  exact hu I J

/-- Transfers smooth boundary of `S.Ω ⊂ ℂⁿ` to `((cnRealEquiv n) '' S.Ω) ⊂ ℝ^{2n}`. -/
theorem w9KohnNirenberg_hasSmoothBoundary_tangentialSpace {n : ℕ} (S : C83.W9.Setting n) :
    ∀ p' ∈ frontier ((cnRealEquiv n) '' S.Ω), ∃ ρ' : C87.TangentialSpace (2 * n) → ℝ,
      ∃ U' ∈ 𝓝 p', ContDiffOn ℝ ∞ ρ' U' ∧
        (∀ x' ∈ U', x' ∈ (cnRealEquiv n) '' S.Ω ↔ ρ' x' < 0) ∧ fderiv ℝ ρ' p' ≠ 0 := by
  exact hasSmoothBoundary_image_linearIsometryEquiv (cnRealEquiv n) S.hasSmoothBoundary_Ω

/-- Transfers boundedness `S.Ω ⊆ Metric.ball 0 S.D` to `((cnRealEquiv n) '' S.Ω) ⊆ Metric.ball 0 S.D`. -/
theorem w9KohnNirenberg_subset_ball_tangentialSpace {n : ℕ} (S : C83.W9.Setting n) :
    ((cnRealEquiv n) '' S.Ω) ⊆ Metric.ball (0 : C87.TangentialSpace (2 * n)) S.D := by
  rintro x ⟨z, hz, rfl⟩
  have hnorm : ‖(cnRealEquiv n) z‖ = ‖z‖ := (cnRealEquiv n).norm_map z
  have hzball : dist z 0 < S.D := Metric.mem_ball.mp (S.Ω_sub_ball hz)
  rw [Metric.mem_ball, dist_zero_right, hnorm]
  rwa [dist_zero_right] at hzball

/-- Exact two-sided equivalence on `C87.TangentialSpace d = ℝ^d` between `MemHs s F` (using
Mathlib's `Lp.fourierTransformₗᵢ` and `(1 + ‖ξ‖²)^s`) and `Catlin.C87.sobolevNormSqFn s F < ⊤`
(using Catlin's `(2π)^{-d/2}` unitary Fourier transform `C87.fourier d` and `japaneseBracket ξ ^ (2s)`). -/
theorem w9KohnNirenberg_memHs_iff_c87_sobolevNormSqFn {d : ℕ} (s : ℝ)
    (F : C87.TangentialSpace d → ℂ) :
    MemHs s F ↔ C87.sobolevNormSqFn s F < ⊤ := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by
    linarith [Real.two_le_pi]
  have h2pi_sq_ge1 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith
  have hpow_l2 : ∀ g : C87.L2Rd d,
      C87.sobolevNormSqL2 s g =
        ∫⁻ η : C87.TangentialSpace d,
          ENNReal.ofReal ((1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s) *
            ‖((FourierTransform.fourier g : C87.L2Rd d) : C87.TangentialSpace d → ℂ) η‖ₑ ^ 2 := by
    intro g
    let e : C87.TangentialSpace d ≃ᵐ C87.TangentialSpace d :=
      (Homeomorph.smul (Units.mk0 (2 * Real.pi)⁻¹ (by positivity))).toMeasurableEquiv
    let H : C87.TangentialSpace d → ℝ≥0∞ := fun η =>
      ENNReal.ofReal ((1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s) *
        ‖((FourierTransform.fourier g : C87.L2Rd d) : C87.TangentialSpace d → ℂ) η‖ₑ ^ 2
    have hcongr : C87.sobolevNormSqL2 s g =
        ∫⁻ ξ : C87.TangentialSpace d,
          ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ d) * H (e ξ) := by
      unfold C87.sobolevNormSqL2
      refine lintegral_congr_ae ?_
      filter_upwards [fourier_ae_eq_mathlib_dilated g] with ξ hξ
      have he_apply : e ξ = (2 * Real.pi)⁻¹ • ξ := rfl
      have hscale_x : (2 * Real.pi) • e ξ = ξ := by
        rw [he_apply, smul_smul, mul_inv_cancel₀ h2pi_pos.ne', one_smul]
      have hjap : (C87.japaneseBracket ξ) ^ (2 * s) = (1 + ‖ξ‖ ^ 2) ^ s := by
        rw [C87.japaneseBracket, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
        congr 1
        ring
      rw [hjap, hξ, norm_mul, Complex.norm_of_nonneg (C87.fourierScale_pos d).le,
        mul_pow, C87.fourierScale_sq, ← mul_assoc, mul_comm ((1 + ‖ξ‖ ^ 2) ^ s), mul_assoc,
        ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr h2pi_pos.le) _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      dsimp only [H]
      rw [hscale_x, he_apply]
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h_haar : (∫⁻ ξ : C87.TangentialSpace d, H (e ξ)) =
        ENNReal.ofReal ((2 * Real.pi) ^ d) * ∫⁻ η : C87.TangentialSpace d, H η := by
      calc (∫⁻ ξ : C87.TangentialSpace d, H (e ξ))
          = ∫⁻ η : C87.TangentialSpace d, H η ∂(Measure.map e volume) :=
            (lintegral_map_equiv H e).symm
        _ = ENNReal.ofReal ((2 * Real.pi) ^ d) * ∫⁻ η : C87.TangentialSpace d, H η := by
            change (∫⁻ η : C87.TangentialSpace d, H η
              ∂(Measure.map ((2 * Real.pi)⁻¹ • ·) volume)) = _
            rw [Measure.map_addHaar_smul volume (by positivity : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0),
              lintegral_smul_measure, smul_eq_mul, finrank_euclideanSpace_fin,
              inv_pow, inv_inv, abs_of_pos (pow_pos h2pi_pos d)]
    rw [h_haar, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hcancel : ((2 * Real.pi)⁻¹) ^ d * (2 * Real.pi) ^ d = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ h2pi_pos.ne')]
    rw [hcancel, ENNReal.ofReal_one, one_mul]
  have hwt_bounds : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ η : C87.TangentialSpace d,
        c₁ * (1 + ‖η‖ ^ 2) ^ s ≤ (1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s ∧
        (1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s ≤ c₂ * (1 + ‖η‖ ^ 2) ^ s := by
    have hnorm_smul : ∀ η : C87.TangentialSpace d,
        ‖(2 * Real.pi) • η‖ ^ 2 = (2 * Real.pi) ^ 2 * ‖η‖ ^ 2 := by
      intro η
      rw [norm_smul, Real.norm_of_nonneg h2pi_pos.le, mul_pow]
    have hbase : ∀ η : C87.TangentialSpace d,
        1 + ‖η‖ ^ 2 ≤ 1 + ‖(2 * Real.pi) • η‖ ^ 2 ∧
        1 + ‖(2 * Real.pi) • η‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * (1 + ‖η‖ ^ 2) := by
      intro η
      rw [hnorm_smul]
      constructor
      · nlinarith [sq_nonneg ‖η‖]
      · nlinarith [sq_nonneg ‖η‖]
    by_cases hs0 : 0 ≤ s
    · refine ⟨1, (2 * Real.pi) ^ (2 * s), zero_lt_one, Real.rpow_pos_of_pos h2pi_pos _, fun η => ?_⟩
      obtain ⟨hlo, hhi⟩ := hbase η
      refine ⟨by simpa using Real.rpow_le_rpow (by positivity) hlo hs0, ?_⟩
      calc (1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s
          ≤ ((2 * Real.pi) ^ 2 * (1 + ‖η‖ ^ 2)) ^ s :=
            Real.rpow_le_rpow (by positivity) hhi hs0
        _ = ((2 * Real.pi) ^ 2) ^ s * (1 + ‖η‖ ^ 2) ^ s :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (2 * Real.pi) ^ (2 * s) * (1 + ‖η‖ ^ 2) ^ s := by
            rw [← Real.rpow_natCast (2 * Real.pi) 2, ← Real.rpow_mul h2pi_pos.le]
            norm_num
    · have hs_neg : s ≤ 0 := le_of_not_ge hs0
      refine ⟨(2 * Real.pi) ^ (2 * s), 1, Real.rpow_pos_of_pos h2pi_pos _, zero_lt_one, fun η => ?_⟩
      obtain ⟨hlo, hhi⟩ := hbase η
      refine ⟨?_, by simpa using Real.rpow_le_rpow_of_nonpos (by positivity) hlo hs_neg⟩
      calc (2 * Real.pi) ^ (2 * s) * (1 + ‖η‖ ^ 2) ^ s
          = ((2 * Real.pi) ^ 2) ^ s * (1 + ‖η‖ ^ 2) ^ s := by
            rw [← Real.rpow_natCast (2 * Real.pi) 2, ← Real.rpow_mul h2pi_pos.le]
            norm_num
        _ = ((2 * Real.pi) ^ 2 * (1 + ‖η‖ ^ 2)) ^ s :=
            (Real.mul_rpow (by positivity) (by positivity)).symm
        _ ≤ (1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hhi hs_neg
  obtain ⟨c₁, c₂, hc₁, hc₂, hwt⟩ := hwt_bounds
  classical
  rw [memHs_iff]
  have hc87 : C87.sobolevNormSqFn s F < ⊤ ↔
      ∃ hF : MemLp F 2 (volume : Measure (C87.TangentialSpace d)),
        C87.sobolevNormSqL2 s (hF.toLp F) < ⊤ := by
    unfold C87.sobolevNormSqFn
    by_cases hF : MemLp F 2 (volume : Measure (C87.TangentialSpace d))
    · simp [hF]
    · simp [hF]
  rw [hc87]
  refine exists_congr fun hF => ?_
  rw [hpow_l2 (hF.toLp F)]
  let I : ℝ≥0∞ := ∫⁻ η : C87.TangentialSpace d,
    ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ s) *
      ‖((Lp.fourierTransformₗᵢ (C87.TangentialSpace d) ℂ (hF.toLp F) : C87.L2Rd d) :
        C87.TangentialSpace d → ℂ) η‖ₑ ^ 2
  let J : ℝ≥0∞ := ∫⁻ η : C87.TangentialSpace d,
    ENNReal.ofReal ((1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s) *
      ‖((FourierTransform.fourier (hF.toLp F) : C87.L2Rd d) :
        C87.TangentialSpace d → ℂ) η‖ₑ ^ 2
  have hlo : ENNReal.ofReal c₁ * I ≤ J := by
    change ENNReal.ofReal c₁ * ∫⁻ η, _ ≤ ∫⁻ η, _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun η => ?_
    change ENNReal.ofReal c₁ * (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ s) * _) ≤
      ENNReal.ofReal ((1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s) * _
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc₁.le]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hwt η).1) zero_le
  have hhi : J ≤ ENNReal.ofReal c₂ * I := by
    change ∫⁻ η, _ ≤ ENNReal.ofReal c₂ * ∫⁻ η, _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun η => ?_
    change ENNReal.ofReal ((1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s) * _ ≤
      ENNReal.ofReal c₂ * (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ s) * _)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc₂.le]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hwt η).2) zero_le
  change I < ⊤ ↔ J < ⊤
  constructor
  · intro hI
    exact lt_of_le_of_lt hhi (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI)
  · intro hJ
    have hmul : ENNReal.ofReal c₁ * I < ⊤ := lt_of_le_of_lt hlo hJ
    have hpos_c1 : (0 : ℝ≥0∞) < ENNReal.ofReal c₁ := ENNReal.ofReal_pos.mpr hc₁
    rcases ENNReal.mul_lt_top_iff.mp hmul with ⟨_, hlt⟩ | h0 | h0
    · exact hlt
    · exact absurd h0 hpos_c1.ne'
    · rw [h0]; exact ENNReal.zero_lt_top

end Catlin.Cited
