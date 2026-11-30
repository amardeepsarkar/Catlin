import Catlin.Standard.FourierSobolev.KN.RegEll.Comm.Base
import Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaL2
import Catlin.Standard.FourierSobolev.KN.TanRegEnergyFixedDelta

/-!
# Catlin.Standard.FourierSobolev.KN.RegEll.Comm.DbarCommutator

(K2) `dbar_locFormTanBessel_commutator`: `‖∂̄(T u) - T(∂̄ u)‖² ≤ C · commLowerEnergy u`, uniformly
in `δ > 0`. Shares the Step3/Step4 machinery of `CommutatorQ1` with (K3).

Route: (1) the bound for smooth `φ ∈ SmoothDomQ S p q` (`dbar_comm_smooth`); (2) density at fixed
`δ` (`dbar_comm_closure_abstract`): along the approximants `φ_k` of `InSmoothH1Closure`, the
commutators `[∂̄, T] φ_k` are `L²`-Cauchy (by (1) applied to `φ_k - φ_j`), `T φ_k → T u` and
`T ∂̄ φ_k → T ∂̄ u` in `L²` (fixed-`δ` `L²` package), so `∂̄ (T φ_k)` converges and its limit is
`∂̄ (T u)` (`isWeakDbar_tendsto`); finally `commLowerEnergy φ_k → commLowerEnergy u`.
-/

set_option autoImplicit false

open Catlin MeasureTheory
open scoped ContDiff ENNReal Topology ComplexConjugate InnerProductSpace

namespace Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

open Catlin.Standard.FourierSobolev.KN.CommutatorQ1

open private T_tan normSqH evalFirstOrderOp SliceCCInfOnHalfSpace contDiff_cutoff_chart
  contDiff_cutoff_chart_mul evalFirstOrderOp_comm_T_tan_L2_bound
  normSqH_congr_halfSpace normSqH_eq_integral_norm_sq normSq_integrableOn
  sliceCCInf_of_contDiff_hasCompactSupport tanBesselL2_eq_of_eqOn_halfSpace
  smoothOnClosureW9_smul_real smoothOnClosureW9_dbar smoothOnClosureW9_vartheta
  ofCoeff_pqForm_eq_zero_at coeffIJ_ofCoeff_pqForm coeffIJ_smul_at coeffIJ_congr_at coeffIJ_zero_at
  evalFirstOrderOp_contDiff_hasCompactSupport
  q1_T_tan_ccInf_schwartz_lift q1_tildeCoeff_compact_schwartz_lift
  q1_dbar_vartheta_zero_of_eqOn_open q1_eval_match_ts q1_eval_zero_out
  q1_tildeCoeff_tanBesselL2_lintegral_eq q1_tanBessel_dbar_vartheta_match
  q1_evalFirstOrderOp_congr_halfSpace
  from Catlin.Standard.FourierSobolev.KN.CommutatorQ1

open private l2Inner_pullback_chart from Catlin.Standard.FourierSobolev.KN.BoundaryCoords
open private tildeCoeff_sub' from Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaL2

section DbarCommutatorK2

/-! ### `L²` helpers -/

private lemma k2_l2NormSq_sub_eq_norm_sq {n p q : ℕ} {S : C83.W9.Setting n} {x y : PQForm n p q}
    {X Y : L2G S p q} (hX : X.rep =ᵐ[S.dVg.restrict S.Ω] x) (hY : Y.rep =ᵐ[S.dVg.restrict S.Ω] y) :
    S.l2NormSq (x - y) = ‖X - Y‖ ^ 2 := by
  rw [L2G.norm_sq_eq]
  refine l2NormSq_congr_ae ?_
  filter_upwards [L2G.rep_sub X Y, hX, hY] with z h1 h2 h3
  rw [h1]
  simp only [Pi.sub_apply, h2, h3]

private lemma k2_l2NormSq_eq_norm_sq {n p q : ℕ} {S : C83.W9.Setting n} {x : PQForm n p q}
    {X : L2G S p q} (hX : X.rep =ᵐ[S.dVg.restrict S.Ω] x) :
    S.l2NormSq x = ‖X‖ ^ 2 := by
  rw [L2G.norm_sq_eq]
  exact l2NormSq_congr_ae hX.symm

private lemma k2_sqrt_tendsto_zero {f : ℕ → ℝ} (h : Filter.Tendsto f Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k => Real.sqrt (f k)) Filter.atTop (𝓝 0) := by
  have h' := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h'
  exact h'

/-- `L²` Cauchy sequences of forms converge in `L²(Ω, dV_g)`. -/
private lemma k2_l2_cauchy_limit {n p q : ℕ} {S : C83.W9.Setting n} {f : ℕ → PQForm n p q}
    (hf : ∀ k, C83.W9.MemL2Form S (f k))
    (hcau : ∀ e > 0, ∃ N, ∀ k ≥ N, ∀ j ≥ N, S.l2NormSq (f k - f j) < e) :
    ∃ g, C83.W9.MemL2Form S g ∧
      Filter.Tendsto (fun k => S.l2NormSq (f k - g)) Filter.atTop (𝓝 0) := by
  let a : ℕ → L2G S p q := fun k => L2G.ofForm (f k) (hf k)
  have hdist : ∀ k j, dist (a k) (a j) ^ 2 = S.l2NormSq (f k - f j) := fun k j => by
    rw [dist_eq_norm, k2_l2NormSq_sub_eq_norm_sq (L2G.rep_ofForm (hf k)) (L2G.rep_ofForm (hf j))]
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
  rw [k2_l2NormSq_sub_eq_norm_sq (L2G.rep_ofForm (hf k)) (Filter.EventuallyEq.rfl (f := A.rep))]

/-- `l2NormSq` is continuous along `L²`-convergent sequences. -/
private lemma k2_l2NormSq_tendsto_of_tendsto {n p q : ℕ} {S : C83.W9.Setting n}
    {f : ℕ → PQForm n p q} {g : PQForm n p q}
    (hf : ∀ k, C83.W9.MemL2Form S (f k)) (hg : C83.W9.MemL2Form S g)
    (h : Filter.Tendsto (fun k => S.l2NormSq (f k - g)) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k => S.l2NormSq (f k)) Filter.atTop (𝓝 (S.l2NormSq g)) := by
  let a : ℕ → L2G S p q := fun k => L2G.ofForm (f k) (hf k)
  let A : L2G S p q := L2G.ofForm g hg
  have hconv : Filter.Tendsto a Filter.atTop (𝓝 A) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine (k2_sqrt_tendsto_zero h).congr fun k => ?_
    rw [k2_l2NormSq_sub_eq_norm_sq (L2G.rep_ofForm (hf k)) (L2G.rep_ofForm hg),
      Real.sqrt_sq (norm_nonneg _)]
  have h2 := ((continuous_norm.tendsto A).comp hconv).pow 2
  rw [k2_l2NormSq_eq_norm_sq (L2G.rep_ofForm hg)]
  refine h2.congr fun k => ?_
  simp only [Function.comp_apply]
  rw [k2_l2NormSq_eq_norm_sq (L2G.rep_ofForm (hf k))]

private lemma k2_l2NormSq_sub_comm {n p q : ℕ} {S : C83.W9.Setting n} {x y : PQForm n p q}
    (hx : C83.W9.MemL2Form S x) (hy : C83.W9.MemL2Form S y) :
    S.l2NormSq (x - y) = S.l2NormSq (y - x) := by
  rw [k2_l2NormSq_sub_eq_norm_sq (L2G.rep_ofForm hx) (L2G.rep_ofForm hy),
    k2_l2NormSq_sub_eq_norm_sq (L2G.rep_ofForm hy) (L2G.rep_ofForm hx), norm_sub_rev]

private lemma k2_ae_zero_of_l2NormSq_eq_zero {n p q : ℕ} {S : C83.W9.Setting n}
    {x : PQForm n p q} (hx : C83.W9.MemL2Form S x) (h0 : S.l2NormSq x = 0) :
    x =ᵐ[S.dVg.restrict S.Ω] 0 := by
  have hX : L2G.ofForm x hx = 0 := by
    have h := k2_l2NormSq_eq_norm_sq (L2G.rep_ofForm hx)
    rw [h0] at h
    have h' : ‖L2G.ofForm x hx‖ = 0 := by
      have := h.symm
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    exact norm_eq_zero.mp h'
  have h1 := L2G.rep_ofForm hx
  rw [hX] at h1
  exact h1.symm.trans L2G.rep_zero

private lemma k2_Q1Diag_sub_le {n p q : ℕ} {S : C83.W9.Setting n} (hq : 1 ≤ q)
    {u v : PQForm n p q} (hu : u ∈ C83.W9.DomQ S p q) (hv : v ∈ C83.W9.DomQ S p q) :
    S.Q1Diag (u - v) ≤ 2 * S.Q1Diag u + 2 * S.Q1Diag v := by
  obtain ⟨hu_l2, hdb_u, hds_u⟩ := memL2Form_weakDbar_of_domQ hu
  obtain ⟨hv_l2, hdb_v, hds_v⟩ := memL2Form_weakDbar_of_domQ hv
  have hneg : ∀ {s : ℕ} {x y : PQForm n p s}, C83.W9.MemL2Form S x → C83.W9.MemL2Form S y →
      S.l2NormSq (x - y) ≤ 2 * S.l2NormSq x + 2 * S.l2NormSq y := fun {s} {x y} hx hy => by
    have h := l2NormSq_add_le hx
      (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_neg hy)
    have hn : S.l2NormSq (-y) = S.l2NormSq y := by
      have := k2_l2NormSq_sub_comm (C83.W9.MemL2Form.zero S) hy
      simpa using this
    rw [sub_eq_add_neg]
    linarith
  unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
  rw [l2NormSq_congr_ae (weakDbar_sub_ae hu.1 hv.1),
    l2NormSq_congr_ae (dbarStar_sub_ae hq hu.2 hv.2)]
  linarith [hneg hdb_u hdb_v, hneg hds_u hds_v, hneg hu_l2 hv_l2]

/-- From `√a_k ≤ √a + √b_k`, `√a ≤ √a_k + √b_k` and `b_k → 0`: `a_k → a`. -/
private lemma k2_tendsto_of_sqrt_bounds {a : ℕ → ℝ} {a₀ : ℝ} {b : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (ha₀ : 0 ≤ a₀) (hb : Filter.Tendsto b Filter.atTop (𝓝 0))
    (h1 : ∀ k, Real.sqrt (a k) ≤ Real.sqrt a₀ + Real.sqrt (b k))
    (h2 : ∀ k, Real.sqrt a₀ ≤ Real.sqrt (a k) + Real.sqrt (b k)) :
    Filter.Tendsto a Filter.atTop (𝓝 a₀) := by
  have hsb := k2_sqrt_tendsto_zero hb
  have hs : Filter.Tendsto (fun k => Real.sqrt (a k)) Filter.atTop (𝓝 (Real.sqrt a₀)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hsb
    rw [Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨by linarith [h1 k], by linarith [h2 k]⟩
  have h2' := hs.pow 2
  rw [Real.sq_sqrt ha₀] at h2'
  exact h2'.congr fun k => Real.sq_sqrt (ha k)

/-- Continuity of an energy `E` with `E ≤ C ‖·‖²` and `√E` subadditive along `L²` convergence. -/
private lemma k2_energy_tendsto {n p q : ℕ} {S : C83.W9.Setting n} {E : PQForm n p q → ℝ} {C : ℝ}
    (hE0 : ∀ u, 0 ≤ E u)
    (hEle : ∀ u, C83.W9.MemL2Form S u → E u ≤ C * S.l2NormSq u)
    (hEtri : ∀ u v, C83.W9.MemL2Form S u → C83.W9.MemL2Form S v →
      Real.sqrt (E (u + v)) ≤ Real.sqrt (E u) + Real.sqrt (E v))
    {v : ℕ → PQForm n p q} {v₀ : PQForm n p q} (hv : ∀ k, C83.W9.MemL2Form S (v k))
    (hv₀ : C83.W9.MemL2Form S v₀)
    (h : Filter.Tendsto (fun k => S.l2NormSq (v k - v₀)) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k => E (v k)) Filter.atTop (𝓝 (E v₀)) := by
  have hd : ∀ k, C83.W9.MemL2Form S (v k - v₀) := fun k =>
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub (hv k) hv₀
  have hd' : ∀ k, C83.W9.MemL2Form S (v₀ - v k) := fun k =>
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub hv₀ (hv k)
  have hb : Filter.Tendsto (fun k => C * S.l2NormSq (v k - v₀)) Filter.atTop (𝓝 0) := by
    have := h.const_mul C
    rwa [mul_zero] at this
  refine k2_tendsto_of_sqrt_bounds (fun k => hE0 _) (hE0 _) hb (fun k => ?_) (fun k => ?_)
  · have h1 := hEtri v₀ (v k - v₀) hv₀ (hd k)
    rw [add_sub_cancel] at h1
    refine h1.trans ?_
    gcongr
    exact hEle _ (hd k)
  · have h1 := hEtri (v k) (v₀ - v k) (hv k) (hd' k)
    rw [add_sub_cancel] at h1
    refine h1.trans ?_
    gcongr
    rw [← k2_l2NormSq_sub_comm hv₀ (hv k)]
    exact hEle _ (hd' k)

/-- An operator that is `L²`-bounded and a.e.-linear respects a.e. equality. -/
private lemma k2_congr_ae_of_package {n p q : ℕ} {S : C83.W9.Setting n}
    {T : PQForm n p q → PQForm n p q} {C : ℝ}
    (hmem : ∀ u : PQForm n p q, C83.W9.MemL2Form S u →
      C83.W9.MemL2Form S (T u) ∧ S.l2NormSq (T u) ≤ C * S.l2NormSq u)
    (hlin : ∀ u v : PQForm n p q, C83.W9.MemL2Form S u → C83.W9.MemL2Form S v →
      T (u - v) =ᵐ[S.dVg.restrict S.Ω] T u - T v)
    {a b : PQForm n p q} (ha : C83.W9.MemL2Form S a) (hb : C83.W9.MemL2Form S b)
    (hab : a =ᵐ[S.dVg.restrict S.Ω] b) :
    T a =ᵐ[S.dVg.restrict S.Ω] T b := by
  have hd := Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub ha hb
  have h0 : S.l2NormSq (a - b) = 0 := by
    have hz : a - b =ᵐ[S.dVg.restrict S.Ω] (0 : PQForm n p q) :=
      hab.mono fun z hz => by simp [hz]
    rw [l2NormSq_congr_ae hz, C83.W9.Setting.l2NormSq_zero]
  have hT0 : S.l2NormSq (T (a - b)) = 0 := by
    have h1 := (hmem _ hd).2
    rw [h0, mul_zero] at h1
    exact le_antisymm h1 (S.l2NormSq_nonneg _)
  have hz := k2_ae_zero_of_l2NormSq_eq_zero (hmem _ hd).1 hT0
  filter_upwards [hz, hlin a b ha hb] with z h1 h2
  have h3 := h2.symm.trans h1
  simp only [Pi.sub_apply, Pi.zero_apply] at h3
  exact sub_eq_zero.mp h3

/-! ### Library placeholders -/

/-- Fixed-`δ` `L²` package for `T`: `T` maps `L²(Ω, dV_g)` boundedly into itself and is linear
up to `dV_g`-null sets on `Ω`. (At fixed `δ > 0` the symbol of `Λ_tan^{r, δ, m}` is bounded,
`tanBesselReg_bounds` part 1; the frame change and the cutoff are bounded on `tsupport χ`.)
Placeholder for lib-p10-kn-tanBesselFixedDeltaL2. -/
private lemma locFormTanBessel_l2_package {n p q : ℕ} (S : C83.W9.Setting n)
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

/-- Fixed-`δ` `L²` bound and subadditivity of the tangential energy `tanRegEnergy`: at fixed
`δ > 0` and `t ≤ 2m` the symbol of `Λ_tan^{t, δ, m}` is bounded, `Λ_tan^{t, δ, m}` is linear on
`L²(H₋)`, and `u ↦ (χ u)~_{IJ}` is `L²`-bounded (change of variables `Ψ` on the compact set
`tsupport χ ⊆ U_c`), so `√(tanRegEnergy · )` is an `L²`-bounded seminorm.
Placeholder for a library lemma (requested alongside lib-p10-kn-tanBesselFixedDeltaL2). -/
private lemma tanRegEnergy_fixedDelta_l2 {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (t : ℝ) (m : ℕ) (ht : t ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ u : PQForm n p q, C83.W9.MemL2Form S u →
        tanRegEnergy S sys t δ m χ u ≤ C * S.l2NormSq u) ∧
      (∀ u v : PQForm n p q, C83.W9.MemL2Form S u → C83.W9.MemL2Form S v →
        Real.sqrt (tanRegEnergy S sys t δ m χ (u + v)) ≤
          Real.sqrt (tanRegEnergy S sys t δ m χ u) + Real.sqrt (tanRegEnergy S sys t δ m χ v)) :=
  Catlin.Standard.FourierSobolev.KN.TanRegEnergyFixedDelta.tanRegEnergy_fixedDelta_l2 S sys hU hU_sub hχ_cd hχ_cs hχ_sub t m ht hδ

/-- An energy `E` with `E ≤ C ‖·‖²` and `√E` subadditive respects a.e. equality. -/
private lemma k2_energy_congr_ae {n p q : ℕ} {S : C83.W9.Setting n} {E : PQForm n p q → ℝ}
    {C : ℝ} (hE0 : ∀ u, 0 ≤ E u)
    (hEle : ∀ u, C83.W9.MemL2Form S u → E u ≤ C * S.l2NormSq u)
    (hEtri : ∀ u v, C83.W9.MemL2Form S u → C83.W9.MemL2Form S v →
      Real.sqrt (E (u + v)) ≤ Real.sqrt (E u) + Real.sqrt (E v))
    {a b : PQForm n p q} (ha : C83.W9.MemL2Form S a) (hb : C83.W9.MemL2Form S b)
    (hab : a =ᵐ[S.dVg.restrict S.Ω] b) : E a = E b := by
  have hzero : ∀ {x y : PQForm n p q}, C83.W9.MemL2Form S x → C83.W9.MemL2Form S y →
      x =ᵐ[S.dVg.restrict S.Ω] y → Real.sqrt (E y) ≤ Real.sqrt (E x) := by
    intro x y hx hy hxy
    have hd := Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub hy hx
    have h0 : S.l2NormSq (y - x) = 0 := by
      have hz : y - x =ᵐ[S.dVg.restrict S.Ω] (0 : PQForm n p q) :=
        hxy.mono fun z hz => by simp [hz]
      rw [l2NormSq_congr_ae hz, C83.W9.Setting.l2NormSq_zero]
    have hE : E (y - x) = 0 := by
      have h1 := hEle _ hd
      rw [h0, mul_zero] at h1
      exact le_antisymm h1 (hE0 _)
    have h2 := hEtri x (y - x) hx hd
    rw [add_sub_cancel, hE, Real.sqrt_zero, add_zero] at h2
    exact h2
  have h1 := hzero ha hb hab
  have h2 := hzero hb ha hab.symm
  exact (Real.sqrt_inj (hE0 a) (hE0 b)).mp (le_antisymm h2 h1)

/-! ### Step 1: the smooth level -/

/-- On `H₋`, applying `T_tan` to a smooth chart lift of `(χ₁ u)~` reproduces the chart
coefficients of `locFormTanBessel S sys r δ m χ u`. -/
private lemma k2_locFormTanBessel_tildeCoeff_eq {n p s : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (r δ : ℝ) (m : ℕ) (hδ : 0 < δ) (hm0 : r ≤ (2 * m : ℝ))
    (χ χ₁ : Cn n → ℝ) (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    (χtd : C87.ChartSpace n → ℝ)
    (hχtd_in : ∀ y ∈ sys.Ψ '' sys.Uc, χtd y = χ (sys.Ψinv y))
    (hχtd_out : ∀ y, y ∉ sys.Ψ '' sys.Uc → χtd y = 0)
    (hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)))
    (hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)))
    (u : PQForm n p s) (G : FormIdx n p s → C87.ChartSpace n → ℂ)
    (hG_cd : ∀ b, ContDiff ℝ ∞ (G b))
    (hG_eq : ∀ b y, y.2 ≤ 0 →
      G b y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • u z) b.1 b.2 y) :
    ∀ b (y : C87.ChartSpace n), y.2 < 0 →
      T_tan r δ m χtd (G b) y =
        C83.W9.tildeCoeff sys (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) b.1 b.2 y := by
  classical
  let u₁ : PQForm n p s := fun z => (χ₁ z : ℂ) • u z
  intro b y hy
  have h1_sl := sliceCCInf_of_contDiff_hasCompactSupport (hχC_cd.mul (hG_cd b)) hχC_cs.mul_right
  have heq_w : ∀ w : C87.ChartSpace n, w.2 < 0 →
      C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) b.1 b.2 w = (χtd w : ℂ) * G b w := by
    intro w hw
    rw [hG_eq b w hw.le]
    by_cases hwUc : w ∈ sys.Ψ '' sys.Uc
    · have htc1 : C83.W9.tildeCoeff sys u₁ b.1 b.2 w = sys.coeffIJ u₁ b.1 b.2 (sys.Ψinv w) := by
        dsimp only [C83.W9.tildeCoeff]; simp only [hwUc, hw.le, and_self, ↓reduceIte]
      have htc2 : C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) b.1 b.2 w =
          sys.coeffIJ (fun z => (χ z : ℂ) • u z) b.1 b.2 (sys.Ψinv w) := by
        dsimp only [C83.W9.tildeCoeff]; simp only [hwUc, hw.le, and_self, ↓reduceIte]
      rw [htc1, htc2, ← coeffIJ_smul_at sys (χtd w : ℂ) u₁ b.1 b.2 (sys.Ψinv w)]
      refine coeffIJ_congr_at sys b.1 b.2 ?_
      have hχw : χtd w = χ (sys.Ψinv w) := hχtd_in w hwUc
      dsimp only [u₁]
      rw [hχw, smul_smul]
      by_cases hts : sys.Ψinv w ∈ tsupport χ
      · rw [hχ_eq _ hts, Complex.ofReal_one, mul_one]
      · simp [image_eq_zero_of_notMem_tsupport hts]
    · have hχw : χtd w = 0 := hχtd_out w hwUc
      have htc2 : C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) b.1 b.2 w = 0 := by
        dsimp only [C83.W9.tildeCoeff]; simp only [hwUc, false_and, ↓reduceIte]
      rw [htc2, hχw, Complex.ofReal_zero, zero_mul]
  dsimp only [T_tan]
  rw [← tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm0 h1_sl heq_w hy]
  by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
  · have hzUc := sys.mapsTo_Ψinv hyUc
    have hχy : χtd y = χ (sys.Ψinv y) := hχtd_in y hyUc
    have htc : C83.W9.tildeCoeff sys (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) b.1 b.2 y =
        sys.coeffIJ (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) b.1 b.2 (sys.Ψinv y) := by
      dsimp only [C83.W9.tildeCoeff]; simp only [hyUc, hy.le, and_self, ↓reduceIte]
    rw [hχy, htc]
    dsimp only [TangentialBesselOp.locFormTanBessel]
    rw [coeffIJ_ofCoeff_pqForm sys hzUc]
    simp only [hzUc, ↓reduceIte, sys.right_inv hyUc]
  · have hχy : χtd y = 0 := hχtd_out y hyUc
    have htc : C83.W9.tildeCoeff sys (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) b.1 b.2 y = 0 := by
      dsimp only [C83.W9.tildeCoeff]; simp only [hyUc, false_and, ↓reduceIte]
    rw [hχy, htc, Complex.ofReal_zero, zero_mul]

/-- Classical form of the smooth level (chart computation, `CommutatorQ1` Step3/Step4): for
`W ∈ SmoothDomQ S p q`, `‖∂̄(T W) - T(∂̄ W)‖² ≤ C (‖Λ^{r_prev+ε}_δ(χ₁ W)‖² + ‖Λ^{r_prev}_δ(χ₁ ∂̄W)‖²
+ ‖Λ^{r_prev}_δ(χ₁ ϑW)‖²)`, uniformly in `δ > 0`. -/
private lemma dbar_comm_smooth_classical {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ U)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {ε r_prev r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hrp0 : 0 ≤ r_prev) (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ W : PQForm n p q, W ∈ SmoothDomQ S p q →
      S.l2NormSq (S.dbar (TangentialBesselOp.locFormTanBessel S sys r δ m χ W) -
          TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.dbar W)) ≤
        C * (tanRegEnergy S sys (r_prev + ε) δ m χ₁ W +
          tanRegEnergy S sys r_prev δ m χ₁ (S.dbar W) +
          tanRegEnergy S sys r_prev δ m χ₁ (S.vartheta W)) := by
  -- Chart set-up, verbatim from `CommutatorQ1.q1_tanBessel_commutator_bound`.
  classical
  let _ := hrp0
  have hrp_le : r_prev ≤ (2 * m : ℝ) := by linarith
  have hre_le : r_prev + ε ≤ (2 * m : ℝ) := by linarith
  have hm0 : r ≤ (2 * m : ℝ) := by linarith
  obtain ⟨data, hD1T_uc, hD1Z_uc, hD2T_uc, hD2Z_uc, hS_mat, hchart_dbar_theta, hq1_chart⟩ :=
    BoundaryCoords.q1_chart_expression S sys hp hqn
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
  obtain ⟨η₁, hη₁_cd, hη₁_cs, hη₁_sub, hη₁_bdd, hη₁_one⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact hKy_comp sys.isOpen_image hKy_sub_img
  have hη₁_ts : ∀ y ∈ tsupport χtd, η₁ y = 1 := fun y hy => hη₁_one y (hχtd_ts_Ky hy)
  let κtd_fn : C87.ChartSpace n → ℝ := fun y => if y ∈ sys.Ψ '' sys.Uc then η₁ y * sys.tildeKappa y else 0
  let κtd_inv : C87.ChartSpace n → ℝ := fun y => if y ∈ sys.Ψ '' sys.Uc then η₁ y * (sys.tildeKappa y)⁻¹ else 0
  have hκ_c_lift := contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub
    (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa)
  have hκi_c_lift := contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub
    (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (sys.contDiffOn_tildeKappa.inv fun y hy => (sys.tildeKappa_pos hy).ne'))
  have hκ_fn_eq : κtd_fn = fun y => (if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * (sys.tildeKappa y : ℂ) else 0).re := by
    funext y; dsimp only [κtd_fn]; split_ifs
    · rw [← Complex.ofReal_mul, Complex.ofReal_re]
    · exact Complex.zero_re.symm
  have hκi_fn_eq : κtd_inv = fun y => (if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * Complex.ofRealCLM ((sys.tildeKappa y)⁻¹) else 0).re := by
    funext y; dsimp only [κtd_inv]; split_ifs
    · rw [Complex.ofRealCLM_apply, ← Complex.ofReal_mul, Complex.ofReal_re]
    · exact Complex.zero_re.symm
  have hκ_cd : ContDiff ℝ ∞ κtd_fn := hκ_fn_eq ▸ Complex.reCLM.contDiff.comp hκ_c_lift.1
  have hκ_cs : HasCompactSupport κtd_fn := hκ_fn_eq ▸ hκ_c_lift.2.1.comp_left Complex.zero_re
  have hκi_cd : ContDiff ℝ ∞ κtd_inv := hκi_fn_eq ▸ Complex.reCLM.contDiff.comp hκi_c_lift.1
  have hκi_cs : HasCompactSupport κtd_inv := hκi_fn_eq ▸ hκi_c_lift.2.1.comp_left Complex.zero_re
  have hκC_cd : ContDiff ℝ ∞ (fun z => (κtd_fn z : ℂ)) := Complex.ofRealCLM.contDiff.comp hκ_cd
  have hκC_cs : HasCompactSupport (fun z => (κtd_fn z : ℂ)) := hκ_cs.comp_left Complex.ofReal_zero
  have hκ_nn : ∀ y, 0 ≤ κtd_fn y := fun y => by
    dsimp only [κtd_fn]; split_ifs with hyUc
    · exact mul_nonneg (hη₁_bdd y).1 (sys.tildeKappa_pos hyUc).le
    · exact le_rfl
  have hκ_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → κtd_fn y = η₁ y * sys.tildeKappa y := fun y hyUc => by
    dsimp only [κtd_fn]; simp only [hyUc, ↓reduceIte]
  have hκi_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → κtd_inv y = η₁ y * (sys.tildeKappa y)⁻¹ := fun y hyUc => by
    dsimp only [κtd_inv]; simp only [hyUc, ↓reduceIte]
  have hκ_inv_eq : ∀ y ∈ tsupport χtd, κtd_fn y * κtd_inv y = 1 := fun y hy => by
    have hyUc := hχtd_ts_img hy
    rw [hκ_def y hyUc, hκi_def y hyUc, hη₁_ts y hy, one_mul, one_mul]
    exact mul_inv_cancel₀ (sys.tildeKappa_pos hyUc).ne'
  let K_tk : Set (C87.ChartSpace n) := tsupport χtd ∪ {sys.Ψ S.z₀}
  have hKtk_ne : K_tk.Nonempty := ⟨sys.Ψ S.z₀, Or.inr rfl⟩
  have hKtk_comp : IsCompact K_tk := hχtd_cs.isCompact.union isCompact_singleton
  have hKtk_sub : K_tk ⊆ sys.Ψ '' sys.Uc :=
    Set.union_subset hχtd_ts_img (Set.singleton_subset_iff.mpr ⟨S.z₀, sys.z₀_mem_Uc, rfl⟩)
  obtain ⟨y_min, hy_min_K, hy_min⟩ :=
    hKtk_comp.exists_isMinOn hKtk_ne (sys.contDiffOn_tildeKappa.continuousOn.mono hKtk_sub)
  let κ_min : ℝ := sys.tildeKappa y_min
  have hκmin0 : 0 < κ_min := sys.tildeKappa_pos (hKtk_sub hy_min_K)
  have hκ_lo : ∀ y ∈ tsupport χtd, κ_min ≤ κtd_fn y := fun y hy => by
    rw [hκ_def y (hχtd_ts_img hy), hη₁_ts y hy, one_mul]
    exact hy_min (Or.inl hy)
  obtain ⟨κ_max_raw, hκ_bdd_raw⟩ := hκ_cs.exists_bound_of_continuous hκ_cd.continuous
  let κ_max : ℝ := max κ_max_raw 0
  have hκmax0 : 0 ≤ κ_max := le_max_right _ _
  have hκ_bdd : ∀ y, |κtd_fn y| ≤ κ_max := fun y => by
    have h1 := hκ_bdd_raw y
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  let atd : C87.ChartSpace n → ℂ := fun y =>
    if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * (sys.aFn y : ℂ) else 0
  let atd_inv : C87.ChartSpace n → ℂ := fun y =>
    if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * ((sys.aFn y : ℂ)⁻¹) else 0
  have hatd_lift := contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub
    (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn)
  have hatdi_lift := contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn).inv fun y hy =>
      Complex.ofReal_ne_zero.mpr (sys.aFn_pos hy).ne')
  have hatd_cd : ContDiff ℝ ∞ atd := hatd_lift.1
  have hatd_cs : HasCompactSupport atd := hatd_lift.2.1
  have hatdi_cd : ContDiff ℝ ∞ atd_inv := hatdi_lift.1
  have hatdi_cs : HasCompactSupport atd_inv := hatdi_lift.2.1
  have hatd_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → atd y = (η₁ y : ℂ) * (sys.aFn y : ℂ) := fun y hyUc => by
    dsimp only [atd]; simp only [hyUc, ↓reduceIte]
  have hatd_inv_eq : ∀ y : C87.ChartSpace n, (χtd y : ℂ) * (atd y * atd_inv y) = (χtd y : ℂ) := fun y => by
    by_cases hy : y ∈ tsupport χtd
    · have hyUc := hχtd_ts_img hy
      have ha_ne : (sys.aFn y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.aFn_pos hyUc).ne'
      dsimp only [atd, atd_inv]
      simp only [hyUc, ↓reduceIte, hη₁_ts y hy, Complex.ofReal_one, one_mul, mul_inv_cancel₀ ha_ne, mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  let D1Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ :=
    fun i y a' b => if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * data.D1Tan i y a' b else 0
  let D1Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ :=
    fun y a' b => if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * data.D1Zero y a' b else 0
  let D2Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
    fun i y a'' b => if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * data.D2Tan i y a'' b else 0
  let D2Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
    fun y a'' b => if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * data.D2Zero y a'' b else 0
  have hD1T_p := fun i a' b => contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub (hD1T_uc i a' b)
  have hD1Z_p := fun a' b => contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub (hD1Z_uc a' b)
  have hD2T_p := fun i a'' b => contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub (hD2T_uc i a'' b)
  have hD2Z_p := fun a'' b => contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub (hD2Z_uc a'' b)
  have hD1T_sm : ∀ i y, y ∈ sys.Ψ '' sys.Uc → D1Tantd i y = (η₁ y : ℂ) • data.D1Tan i y := fun i y hy => by
    ext a' b; dsimp only [D1Tantd]; simp [hy]
  have hD1Z_sm : ∀ y, y ∈ sys.Ψ '' sys.Uc → D1Zerotd y = (η₁ y : ℂ) • data.D1Zero y := fun y hy => by
    ext a' b; dsimp only [D1Zerotd]; simp [hy]
  have hD2T_sm : ∀ i y, y ∈ sys.Ψ '' sys.Uc → D2Tantd i y = (η₁ y : ℂ) • data.D2Tan i y := fun i y hy => by
    ext a'' b; dsimp only [D2Tantd]; simp [hy]
  have hD2Z_sm : ∀ y, y ∈ sys.Ψ '' sys.Uc → D2Zerotd y = (η₁ y : ℂ) • data.D2Zero y := fun y hy => by
    ext a'' b; dsimp only [D2Zerotd]; simp [hy]
  have hχtd_in : ∀ y ∈ sys.Ψ '' sys.Uc, χtd y = χ (sys.Ψinv y) := fun y hyUc => by
    dsimp only [χtd]; simp only [hyUc, ↓reduceIte]
  have hχtd_out : ∀ y, y ∉ sys.Ψ '' sys.Uc → χtd y = 0 := fun y hyUc => by
    dsimp only [χtd]; simp only [hyUc, ↓reduceIte]
  obtain ⟨C_l2_1, _, h_l2_1⟩ := evalFirstOrderOp_comm_T_tan_L2_bound S hq1 r_prev r ε m hre_le hr_lo hr_hi
    hε0 hε1 χtd hχtd_cd hχtd_cs atd atd_inv hatd_cd hatd_cs hatdi_cd hatdi_cs hatd_inv_eq
    data.S1 D1Tantd D1Zerotd (fun i a' b => (hD1T_p i a' b).1) (fun i a' b => (hD1T_p i a' b).2.1)
    (fun a' b => (hD1Z_p a' b).1) (fun a' b => (hD1Z_p a' b).2.1) data hS_mat
    D1Tantd D1Zerotd (fun i a' b => (hD1T_p i a' b).1) (fun i a' b => (hD1T_p i a' b).2.1)
    (fun a' b => (hD1Z_p a' b).1) (fun a' b => (hD1Z_p a' b).2.1)
    D2Tantd D2Zerotd (fun i a'' b => (hD2T_p i a'' b).1) (fun i a'' b => (hD2T_p i a'' b).2.1)
    (fun a'' b => (hD2Z_p a'' b).1) (fun a'' b => (hD2Z_p a'' b).2.1)
  refine ⟨max (κ_max * (Fintype.card (FormIdx n p (q + 1)) : ℝ) * C_l2_1) 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun {δ} hδ W hW => ?_⟩
  -- Remaining chart computation: see the handoff note of `pf-p10-kn-re-k2`.
  set X : ℝ := tanRegEnergy S sys (r_prev + ε) δ m χ₁ W +
    tanRegEnergy S sys r_prev δ m χ₁ (S.dbar W) +
    tanRegEnergy S sys r_prev δ m χ₁ (S.vartheta W) with hX
  have hX0 : 0 ≤ X := by
    rw [hX]
    linarith [tanRegEnergy_nonneg S sys (r_prev + ε) δ m χ₁ W,
      tanRegEnergy_nonneg S sys r_prev δ m χ₁ (S.dbar W),
      tanRegEnergy_nonneg S sys r_prev δ m χ₁ (S.vartheta W)]
  let Φ : PQForm n p q := TangentialBesselOp.locFormTanBessel S sys r δ m χ W
  let TdW : PQForm n p (q + 1) := TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.dbar W)
  let F : PQForm n p (q + 1) := S.dbar Φ - TdW
  let W₁ : PQForm n p q := fun z => (χ₁ z : ℂ) • W z
  have hW_sm : C83.W9.SmoothOnClosureW9 S.Ω W := hW.1
  have hW_bc : ∀ z ∈ frontier S.Ω, BoundaryCoords.VanishesNormalIntrinsic S z (W z) := hW.2
  have hW_bn : ∀ z ∈ frontier S.Ω ∩ U, C83.W9.VanishesNormalAt S z (W z) := fun z hz =>
    (BoundaryCoords.vanishesNormalIntrinsic_iff_vanishesNormalAt hz.1
      (S.frontier_sub_Nhd hz.1) (sys.Uc_sub_Vr (hU_sub hz.2)) (W z)).mp (hW_bc z hz.1)
  have hΦ_dpq_U : Φ ∈ C83.W9.DpqW9 S U p q :=
    (TangentialBesselOp.tanBesselReg_bounds S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm).2.2
      hδ hW_sm hq1 hqn hW_bn
  have hΦ_dpq : Φ ∈ C83.W9.DpqW9 S sys.Uc p q := C83.W9.DpqW9.mono hU_sub hΦ_dpq_U
  have hW₁_sm : C83.W9.SmoothOnClosureW9 S.Ω W₁ := smoothOnClosureW9_smul_real S hχ₁_cd hW_sm
  have hW₁_van_ts : ∀ z : Cn n, z ∉ tsupport χ₁ → W₁ z = 0 := fun z hz => by
    simp [W₁, image_eq_zero_of_notMem_tsupport hz]
  have hW₁_van_Uc : C83.W9.VanishesOutsideCompactInClosure S.Ω sys.Uc W₁ :=
    ⟨tsupport χ₁ ∩ closure S.Ω, hχ₁_cs.isCompact.inter_right isClosed_closure,
      fun z hz => ⟨hU_sub (hχ₁_sub hz.1), hz.2⟩,
      fun z hzcl hz => hW₁_van_ts z fun hts => hz ⟨hts, hzcl⟩⟩
  have hdbarW_cut_sm : C83.W9.SmoothOnClosureW9 S.Ω (fun z => (χ₁ z : ℂ) • S.dbar W z) :=
    smoothOnClosureW9_smul_real S hχ₁_cd (smoothOnClosureW9_dbar S hW_sm)
  have hvarthetaW_cut_sm : C83.W9.SmoothOnClosureW9 S.Ω (fun z => (χ₁ z : ℂ) • S.vartheta W z) :=
    smoothOnClosureW9_smul_real S hχ₁_cd (smoothOnClosureW9_vartheta S hW_sm)
  have hdbarW_cut_van : ∀ z : Cn n, z ∉ tsupport χ₁ → ((χ₁ z : ℂ) • S.dbar W z) = 0 := fun z hz => by
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hvarthetaW_cut_van : ∀ z : Cn n, z ∉ tsupport χ₁ → ((χ₁ z : ℂ) • S.vartheta W z) = 0 := fun z hz => by
    simp [image_eq_zero_of_notMem_tsupport hz]
  -- Smooth compactly supported lifts of `(χ₁ W)~`, `Φ~`, `(χ₁ ∂̄W)~`, `(χ₁ ϑW)~`.
  have hGW_ex := fun b : FormIdx n p q => q1_tildeCoeff_compact_schwartz_lift sys hU_sub
    hχ₁_cs.isCompact hχ₁_sub hW₁_sm hW₁_van_ts b.1 b.2
  choose G_W hGW_cd hGW_cs hGW_eq using hGW_ex
  have hGW : ∀ b, ContDiff ℝ ∞ (G_W b) ∧ HasCompactSupport (G_W b) := fun b => ⟨hGW_cd b, hGW_cs b⟩
  have hGΦ_ex := fun b : FormIdx n p q => q1_T_tan_ccInf_schwartz_lift r δ m hδ hm0
    hχtd_cd hχtd_cs (hGW_cd b) (hGW_cs b)
  choose G_Φ hGΦ_cd hGΦ_cs hGΦ_eq_T hGΦ_out using hGΦ_ex
  have hGΦ : ∀ b, ContDiff ℝ ∞ (G_Φ b) ∧ HasCompactSupport (G_Φ b) := fun b => ⟨hGΦ_cd b, hGΦ_cs b⟩
  have hFd_ex := fun a' : FormIdx n p (q + 1) => q1_tildeCoeff_compact_schwartz_lift sys hU_sub
    hχ₁_cs.isCompact hχ₁_sub hdbarW_cut_sm hdbarW_cut_van a'.1 a'.2
  choose F_dbar hFd_cd hFd_cs hFd_eq using hFd_ex
  have hFv_ex := fun a'' : FormIdx n p (q - 1) => q1_tildeCoeff_compact_schwartz_lift sys hU_sub
    hχ₁_cs.isCompact hχ₁_sub hvarthetaW_cut_sm hvarthetaW_cut_van a''.1 a''.2
  choose F_vartheta hFv_cd hFv_cs hFv_eq using hFv_ex
  have hFd : ∀ a', SliceCCInfOnHalfSpace (F_dbar a') ∧
      MemLp (F_dbar a') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun a' =>
    ⟨sliceCCInf_of_contDiff_hasCompactSupport (hFd_cd a') (hFd_cs a'),
      ((hFd_cd a').continuous.memLp_of_hasCompactSupport (hFd_cs a') : MemLp _ 2 volume).restrict _⟩
  have hFv : ∀ a'', SliceCCInfOnHalfSpace (F_vartheta a'') ∧
      MemLp (F_vartheta a'') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun a'' =>
    ⟨sliceCCInf_of_contDiff_hasCompactSupport (hFv_cd a'') (hFv_cs a''),
      ((hFv_cd a'').continuous.memLp_of_hasCompactSupport (hFv_cs a'') : MemLp _ 2 volume).restrict _⟩
  -- Chart coefficients of `Φ` and `TdW` on `H₋`.
  have hΦ_tc_eq : ∀ b (y : C87.ChartSpace n), y.2 < 0 →
      G_Φ b y = C83.W9.tildeCoeff sys Φ b.1 b.2 y := fun b y hy =>
    (hGΦ_eq_T b y hy).trans
      (k2_locFormTanBessel_tildeCoeff_eq sys r δ m hδ hm0 χ χ₁ hχ_eq χtd hχtd_in hχtd_out
        hχC_cd hχC_cs W G_W hGW_cd hGW_eq b y hy)
  have hTdW_tc_eq : ∀ c (y : C87.ChartSpace n), y.2 < 0 →
      T_tan r δ m χtd (F_dbar c) y = C83.W9.tildeCoeff sys TdW c.1 c.2 y :=
    k2_locFormTanBessel_tildeCoeff_eq sys r δ m hδ hm0 χ χ₁ hχ_eq χtd hχtd_in hχtd_out
      hχC_cd hχC_cs (S.dbar W) F_dbar hFd_cd hFd_eq
  -- Match `F_dbar` and `F_vartheta` with `evalFirstOrderOp G_W` on `tsupport χtd ∩ H₋`.
  obtain ⟨hFd_eq_eval1_ts, hFv_eq_eval2_ts⟩ := q1_tanBessel_dbar_vartheta_match sys hU_sub hχ_cd
    hχ_sub hχ_eq χtd η₁ hχtd_ts_Ky hχtd_ts_img hη₁_ts atd hatd_def data D1Tantd D1Zerotd
    D2Tantd D2Zerotd hD1T_sm hD1Z_sm hD2T_sm hD2Z_sm W hW_sm hW₁_sm hW₁_van_Uc hchart_dbar_theta
    G_W F_dbar F_vartheta hGW_eq hFd_eq hFv_eq
  -- Smooth compactly supported lift of `T_tan (evalFirstOrderOp G_W)`.
  let E1W : FormIdx n p (q + 1) → C87.ChartSpace n → ℂ := fun c =>
    evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_W c
  have hE1W_p : ∀ c, ContDiff ℝ ∞ (E1W c) ∧ HasCompactSupport (E1W c) := fun c =>
    evalFirstOrderOp_contDiff_hasCompactSupport S.hn atd hatd_cd hatd_cs data.S1 D1Tantd D1Zerotd
      (fun i a' b => (hD1T_p i a' b).1) (fun i a' b => (hD1T_p i a' b).2.1)
      (fun a' b => (hD1Z_p a' b).1) (fun a' b => (hD1Z_p a' b).2.1) G_W hGW c
  have hTE1W_ex := fun c : FormIdx n p (q + 1) => q1_T_tan_ccInf_schwartz_lift r δ m hδ hm0
    hχtd_cd hχtd_cs (hE1W_p c).1 (hE1W_p c).2
  choose T_E1W hTE1W_cd hTE1W_cs hTE1W_eq _ using hTE1W_ex
  have hE1Φ_p : ∀ c, ContDiff ℝ ∞ (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ c) ∧
      HasCompactSupport (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ c) := fun c =>
    evalFirstOrderOp_contDiff_hasCompactSupport S.hn atd hatd_cd hatd_cs data.S1 D1Tantd D1Zerotd
      (fun i a' b => (hD1T_p i a' b).1) (fun i a' b => (hD1T_p i a' b).2.1)
      (fun a' b => (hD1Z_p a' b).1) (fun a' b => (hD1Z_p a' b).2.1) G_Φ hGΦ c
  -- Pointwise identification of `(S.dbar Φ)~` and `TdW~` on `H₋`.
  have hdbarΦ_tc_eq : ∀ c (y : C87.ChartSpace n), y.2 < 0 →
      C83.W9.tildeCoeff sys (S.dbar Φ) c.1 c.2 y =
        evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ c y := by
    intro c y hy
    by_cases hy_ts : y ∈ tsupport χtd
    · have hyUc := hχtd_ts_img hy_ts
      have hyΩ : y ∈ sys.Ψ '' (S.Ω ∩ sys.Uc) := by
        rw [sys.image_inter_Ω]; exact ⟨hyUc, hy⟩
      rcases hyΩ with ⟨z, ⟨hzΩ, hzUc⟩, rfl⟩
      have hchart := (hchart_dbar_theta Φ hΦ_dpq.2.2.1 hΦ_dpq.2.2.2.1 (sys.Ψ z)
        ⟨z, ⟨hzUc, hzΩ⟩, rfl⟩).1 c
      rw [hchart]
      exact q1_eval_match_ts sys χtd η₁ hχtd_ts_img hη₁_ts atd hatd_def data.S1
        data.D1Tan data.D1Zero D1Tantd D1Zerotd hD1T_sm hD1Z_sm Φ G_Φ hΦ_tc_eq c hy hy_ts
    · have hz_out := q1_eval_zero_out sys χtd atd data.S1 data.D1Tan data.D1Zero
        D1Tantd D1Zerotd Φ G_Φ hΦ_tc_eq (fun b w _ hw => hGΦ_out b w hw) c hy hy_ts
      rw [hz_out.2]
      by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
      · have hyΩ : y ∈ sys.Ψ '' (S.Ω ∩ sys.Uc) := by
          rw [sys.image_inter_Ω]; exact ⟨hyUc, hy⟩
        rcases hyΩ with ⟨z, ⟨hzΩ, hzUc⟩, rfl⟩
        have hchart := (hchart_dbar_theta Φ hΦ_dpq.2.2.1 hΦ_dpq.2.2.2.1 (sys.Ψ z)
          ⟨z, ⟨hzUc, hzΩ⟩, rfl⟩).1 c
        rw [hchart]
        exact hz_out.1
      · dsimp only [C83.W9.tildeCoeff]; simp only [hyUc, false_and, ↓reduceIte]
  have hTdW_eq_TE1W : ∀ c (y : C87.ChartSpace n), y.2 < 0 →
      C83.W9.tildeCoeff sys TdW c.1 c.2 y = T_tan r δ m χtd (E1W c) y := by
    intro c y hy
    rw [← hTdW_tc_eq c y hy]
    dsimp only [T_tan]
    have hE1W_sl := sliceCCInf_of_contDiff_hasCompactSupport
      (hχC_cd.mul (hE1W_p c).1) hχC_cs.mul_right
    have heq_w : ∀ w : C87.ChartSpace n, w.2 < 0 →
        (χtd w : ℂ) * F_dbar c w = (χtd w : ℂ) * E1W c w := fun w hw => by
      by_cases hw_ts : w ∈ tsupport χtd
      · rw [hFd_eq_eval1_ts c w hw hw_ts]
      · simp [image_eq_zero_of_notMem_tsupport hw_ts]
    rw [tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm0 hE1W_sl heq_w hy]
  have hF_tc_eq_smooth : ∀ c (y : C87.ChartSpace n), y.2 < 0 →
      C83.W9.tildeCoeff sys F c.1 c.2 y =
        evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ c y - T_E1W c y := by
    intro c y hy
    have hsub := congrFun (tildeCoeff_sub' sys (S.dbar Φ) TdW c.1 c.2) y
    simp only [Pi.sub_apply] at hsub
    change C83.W9.tildeCoeff sys (S.dbar Φ - TdW) c.1 c.2 y = _
    rw [hsub, hdbarΦ_tc_eq c y hy, hTdW_eq_TE1W c y hy, ← hTE1W_eq c y hy]
  have hF_tc_eq_comm : ∀ c (y : C87.ChartSpace n), y.2 < 0 →
      C83.W9.tildeCoeff sys F c.1 c.2 y =
        evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd
          (fun b => T_tan r δ m χtd (G_W b)) c y -
        T_tan r δ m χtd (E1W c) y := by
    intro c y hy
    rw [hF_tc_eq_smooth c y hy, hTE1W_eq c y hy,
      q1_evalFirstOrderOp_congr_halfSpace S.hn atd data.S1 D1Tantd D1Zerotd G_Φ
        (fun b => T_tan r δ m χtd (G_W b)) hGΦ_eq_T c hy]
  have hF_tc_memLp : ∀ c : FormIdx n p (q + 1),
      MemLp (fun y => C83.W9.tildeCoeff sys F c.1 c.2 y) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) := by
    intro c
    have hsm_mem : MemLp (fun y => evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ c y -
        T_E1W c y) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      (((hE1Φ_p c).1.continuous.memLp_of_hasCompactSupport (hE1Φ_p c).2 :
        MemLp _ 2 volume).restrict _).sub
      (((hTE1W_cd c).continuous.memLp_of_hasCompactSupport (hTE1W_cs c) :
        MemLp _ 2 volume).restrict _)
    refine hsm_mem.ae_eq ?_
    filter_upwards [MeasureTheory.ae_restrict_mem
      (C87.isOpen_halfSpaceOpen (2 * n - 1)).measurableSet] with y hy
    exact (hF_tc_eq_smooth c y hy).symm
  -- (A) Pull back to the chart (`BoundaryCoords.l2Inner_pullback_chart`; the form is supported in
  -- `tsupport χ ⊆ U_c` and `tildeKappa ≤ κ_max` on `Ky = sys.Ψ '' tsupport χ`).
  have stepA : S.l2NormSq (S.dbar (TangentialBesselOp.locFormTanBessel S sys r δ m χ W) -
      TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.dbar W)) ≤
      κ_max * ∑ c : FormIdx n p (q + 1), normSqH (fun y => C83.W9.tildeCoeff sys
        (S.dbar (TangentialBesselOp.locFormTanBessel S sys r δ m χ W) -
          TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.dbar W)) c.1 c.2 y) := by
    change S.l2NormSq F ≤ κ_max * ∑ c : FormIdx n p (q + 1),
      normSqH (fun y => C83.W9.tildeCoeff sys F c.1 c.2 y)
    have hΦ_van_all : ∀ z : Cn n, z ∉ tsupport χ → Φ z = 0 := fun z hz => by
      have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
      change sys.ofCoeff (PQForm.ofCoeff _) z = 0
      refine ofCoeff_pqForm_eq_zero_at sys _ fun I J => ?_
      by_cases hx : z ∈ sys.Uc
      · simp only [hx, ↓reduceIte, hχ0, Complex.ofReal_zero, zero_mul]
      · simp only [hx, ↓reduceIte]
    have hTdW_van_all : ∀ z : Cn n, z ∉ tsupport χ → TdW z = 0 := fun z hz => by
      have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
      change sys.ofCoeff (PQForm.ofCoeff _) z = 0
      refine ofCoeff_pqForm_eq_zero_at sys _ fun I J => ?_
      by_cases hx : z ∈ sys.Uc
      · simp only [hx, ↓reduceIte, hχ0, Complex.ofReal_zero, zero_mul]
      · simp only [hx, ↓reduceIte]
    have hF_van_Ω : ∀ z ∈ S.Ω, z ∉ tsupport χ → F z = 0 := fun z hzΩ hz => by
      have hd0 : S.dbar Φ z = 0 :=
        (q1_dbar_vartheta_zero_of_eqOn_open S (isClosed_tsupport χ).isOpen_compl
          hΦ_van_all z ⟨hz, hzΩ⟩).1
      simp only [F, Pi.sub_apply, hd0, hTdW_van_all z hz, sub_self]
    have hF_l2 : C83.W9.MemL2Form S F := by
      have hΦ_smDomQ := locFormTanBessel_mem_smoothDomQ S sys hq1 hqn hU hU_sub
        hχ_cd hχ_cs hχ_sub r hδ m hm hW
      obtain ⟨-, hΦwd, -⟩ := BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ
        S hp hqn hΦ_smDomQ.1 hΦ_smDomQ.2
      obtain ⟨-, hWwd, -⟩ := BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ
        S hp hqn hW.1 hW.2
      obtain ⟨C1, -, hmem1, -⟩ := locFormTanBessel_l2_package (p := p) (q := q + 1) S sys
        hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ
      exact Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub
        hΦwd.2.1 (hmem1 (S.dbar W) hWwd.2.1).1
    have hl2_re : S.l2NormSq F = (S.l2Inner F F).re := by
      have hInt := W9KohnNirenberg.integrableOn_fiberInner_of_memL2Form hF_l2 hF_l2
      unfold C83.W9.Setting.l2NormSq C83.W9.Setting.l2Inner
        C83.W9.Setting.fiberNormSq C83.W9.Setting.fiberInner
      exact Complex.reCLM.integral_comp_comm hInt
    have hpull : S.l2Inner F F = ∫ y in C87.halfSpaceOpen (2 * n - 1),
        (∑ c : FormIdx n p (q + 1), C83.W9.tildeCoeff sys F c.1 c.2 y *
          conj (C83.W9.tildeCoeff sys F c.1 c.2 y)) * (sys.tildeKappa y : ℂ) := by
      refine l2Inner_pullback_chart S sys sys.isOpen_Uc Set.Subset.rfl F F ?_ ?_
      · intro z hzΩ hzUc
        have hFz0 := hF_van_Ω z hzΩ fun hts => hzUc (hU_sub (hχ_sub hts))
        simp [C83.W9.Setting.fiberInner, hFz0]
      · intro y _ hy
        simp [C83.W9.tildeCoeff, hy]
    have hF_tc_zero_out_Ky : ∀ (c : FormIdx n p (q + 1)) (y : C87.ChartSpace n), y.2 < 0 → y ∉ Ky →
        C83.W9.tildeCoeff sys F c.1 c.2 y = 0 := by
      intro c y hy hyKy
      by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
      · have hyΩ : y ∈ sys.Ψ '' (S.Ω ∩ sys.Uc) := by
          rw [sys.image_inter_Ω]; exact ⟨hyUc, hy⟩
        rcases hyΩ with ⟨z, ⟨hzΩ, hzUc⟩, rfl⟩
        have hznot : z ∉ tsupport χ := fun hts => hyKy ⟨z, hts, rfl⟩
        dsimp only [C83.W9.tildeCoeff]
        simp only [hyUc, hy.le, and_self, ↓reduceIte, sys.left_inv z hzUc]
        exact coeffIJ_zero_at sys F c.1 c.2 (hF_van_Ω z hzΩ hznot)
      · dsimp only [C83.W9.tildeCoeff]; simp only [hyUc, false_and, ↓reduceIte]
    have hcongr_int :
        (∫ y in C83.W9.HalfSpaceOpen n,
          (∑ c : FormIdx n p (q + 1), C83.W9.tildeCoeff sys F c.1 c.2 y *
            conj (C83.W9.tildeCoeff sys F c.1 c.2 y)) * (sys.tildeKappa y : ℂ)) =
        ∫ y in C83.W9.HalfSpaceOpen n,
          (((∑ c : FormIdx n p (q + 1), ‖C83.W9.tildeCoeff sys F c.1 c.2 y‖ ^ 2) *
            κtd_fn y : ℝ) : ℂ) := by
      refine setIntegral_congr_fun (C87.isOpen_halfSpaceOpen (2 * n - 1)).measurableSet fun y hy => ?_
      have hterm : ∀ c : FormIdx n p (q + 1),
          C83.W9.tildeCoeff sys F c.1 c.2 y * conj (C83.W9.tildeCoeff sys F c.1 c.2 y) =
            ((‖C83.W9.tildeCoeff sys F c.1 c.2 y‖ ^ 2 : ℝ) : ℂ) := fun c => by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hterm, ← Complex.ofReal_sum]
      by_cases hyKy : y ∈ Ky
      · have hκy : κtd_fn y = sys.tildeKappa y := by
          rw [hκ_def y (hKy_sub_img hyKy), hη₁_one y hyKy, one_mul]
        rw [hκy, Complex.ofReal_mul]
      · have hsum0 : (∑ c : FormIdx n p (q + 1), ‖C83.W9.tildeCoeff sys F c.1 c.2 y‖ ^ 2) = 0 :=
          Finset.sum_eq_zero fun c _ => by simp [hF_tc_zero_out_Ky c y hy hyKy]
        rw [hsum0]
        simp
    have hint_c : ∀ c : FormIdx n p (q + 1),
        IntegrableOn (fun y => ‖C83.W9.tildeCoeff sys F c.1 c.2 y‖ ^ 2)
          (C83.W9.HalfSpaceOpen n) volume := fun c => normSq_integrableOn (hF_tc_memLp c)
    have hint_sum : IntegrableOn
        (fun y => ∑ c : FormIdx n p (q + 1), ‖C83.W9.tildeCoeff sys F c.1 c.2 y‖ ^ 2)
        (C83.W9.HalfSpaceOpen n) volume :=
      integrable_finsetSum Finset.univ fun c _ => hint_c c
    have hint_lhs : IntegrableOn
        (fun y => (∑ c : FormIdx n p (q + 1), ‖C83.W9.tildeCoeff sys F c.1 c.2 y‖ ^ 2) * κtd_fn y)
        (C83.W9.HalfSpaceOpen n) volume := by
      refine (hint_sum.const_mul κ_max).mono'
        (hint_sum.aestronglyMeasurable.mul hκ_cd.continuous.aestronglyMeasurable) ?_
      filter_upwards with y
      have hnn : 0 ≤ ∑ c : FormIdx n p (q + 1), ‖C83.W9.tildeCoeff sys F c.1 c.2 y‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact (mul_le_mul_of_nonneg_left (hκ_bdd y) hnn).trans_eq (mul_comm _ _)
    have hl2_eq_real : S.l2NormSq F =
        ∫ y in C83.W9.HalfSpaceOpen n,
          (∑ c : FormIdx n p (q + 1), ‖C83.W9.tildeCoeff sys F c.1 c.2 y‖ ^ 2) * κtd_fn y := by
      rw [hl2_re, hpull, show C87.halfSpaceOpen (2 * n - 1) = C83.W9.HalfSpaceOpen n from rfl,
        hcongr_int]
      have hre := Complex.reCLM.integral_comp_comm
        (Complex.ofRealCLM.integrable_comp hint_lhs)
      simp only [Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re] at hre
      exact hre.symm
    rw [hl2_eq_real]
    have hmono : (∫ y in C83.W9.HalfSpaceOpen n,
        (∑ c : FormIdx n p (q + 1), ‖C83.W9.tildeCoeff sys F c.1 c.2 y‖ ^ 2) * κtd_fn y) ≤
        ∫ y in C83.W9.HalfSpaceOpen n,
          κ_max * ∑ c : FormIdx n p (q + 1), ‖C83.W9.tildeCoeff sys F c.1 c.2 y‖ ^ 2 := by
      refine integral_mono hint_lhs (hint_sum.const_mul κ_max) fun y => ?_
      have hnn : 0 ≤ ∑ c : FormIdx n p (q + 1), ‖C83.W9.tildeCoeff sys F c.1 c.2 y‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hκle : κtd_fn y ≤ κ_max := (le_abs_self _).trans (hκ_bdd y)
      exact (mul_le_mul_of_nonneg_left hκle hnn).trans_eq (mul_comm _ _)
    refine hmono.trans_eq ?_
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum Finset.univ fun c _ => hint_c c]
    refine congrArg (κ_max * ·) (Finset.sum_congr rfl fun c _ => ?_)
    exact (normSqH_eq_integral_norm_sq (hF_tc_memLp c)).symm
  -- (B) On `H₋` the chart coefficients are the chart commutator
  -- `evalFirstOrderOp (T_tan G_W) - T_tan (evalFirstOrderOp G_W)` (with `G_W`, `F_dbar`,
  -- `F_vartheta` the Schwartz lifts of `(χ₁ W)~`, `(χ₁ ∂̄W)~`, `(χ₁ ϑW)~`), so `h_l2_1` and
  -- `q1_tildeCoeff_tanBesselL2_lintegral_eq` bound each by `C_l2_1 · X`.
  have stepB : ∀ c : FormIdx n p (q + 1), normSqH (fun y => C83.W9.tildeCoeff sys
      (S.dbar (TangentialBesselOp.locFormTanBessel S sys r δ m χ W) -
        TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.dbar W)) c.1 c.2 y) ≤
      C_l2_1 * X := by
    intro c
    have hGW_sl : ∀ b, SliceCCInfOnHalfSpace (G_W b) ∧
        MemLp (G_W b) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun b =>
      ⟨sliceCCInf_of_contDiff_hasCompactSupport (hGW_cd b) (hGW_cs b),
        ((hGW_cd b).continuous.memLp_of_hasCompactSupport (hGW_cs b) : MemLp _ 2 volume).restrict _⟩
    have hSW_lint := q1_tildeCoeff_tanBesselL2_lintegral_eq (Ideg := FormIdx n p q)
      (r_prev + ε) δ m hδ hre_le
      (fun b : FormIdx n p q => C83.W9.tildeCoeff sys W₁ b.1 b.2) G_W hGW_sl hGW_eq
    have hSD_lint := q1_tildeCoeff_tanBesselL2_lintegral_eq (Ideg := FormIdx n p (q + 1))
      r_prev δ m hδ hrp_le
      (fun a' : FormIdx n p (q + 1) =>
        C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • S.dbar W z) a'.1 a'.2)
      F_dbar hFd hFd_eq
    have hSV_lint := q1_tildeCoeff_tanBesselL2_lintegral_eq (Ideg := FormIdx n p (q - 1))
      r_prev δ m hδ hrp_le
      (fun a'' : FormIdx n p (q - 1) =>
        C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • S.vartheta W z) a''.1 a''.2)
      F_vartheta hFv hFv_eq
    have hX_eq : X =
        ∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) +
        ∑ a' : FormIdx n p (q + 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_dbar a')) +
        ∑ a'' : FormIdx n p (q - 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_vartheta a'')) := by
      rw [hX]
      unfold tanRegEnergy
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) hSW_lint hSD_lint) hSV_lint
    rw [hX_eq]
    rw [normSqH_congr_halfSpace (hF_tc_eq_comm c)]
    exact h_l2_1 hδ G_W F_dbar F_vartheta hGW
      (fun a' => ⟨(hFd a').1, (hFd a').2, hFd_eq_eval1_ts a'⟩)
      (fun a'' => ⟨(hFv a'').1, (hFv a'').2, hFv_eq_eval2_ts a''⟩) c
  have hsum : ∑ c : FormIdx n p (q + 1), normSqH (fun y => C83.W9.tildeCoeff sys
      (S.dbar (TangentialBesselOp.locFormTanBessel S sys r δ m χ W) -
        TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.dbar W)) c.1 c.2 y) ≤
      (Fintype.card (FormIdx n p (q + 1)) : ℝ) * (C_l2_1 * X) := by
    refine (Finset.sum_le_sum fun c _ => stepB c).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine stepA.trans ((mul_le_mul_of_nonneg_left hsum hκmax0).trans ?_)
  have hle : κ_max * (Fintype.card (FormIdx n p (q + 1)) : ℝ) * C_l2_1 ≤
      max (κ_max * (Fintype.card (FormIdx n p (q + 1)) : ℝ) * C_l2_1) 1 := le_max_left _ _
  have := mul_le_mul_of_nonneg_right hle hX0
  linarith

/-- (K2) at the smooth level: for `φ ∈ SmoothDomQ S p q`,
`‖∂̄(T φ) - T(∂̄ φ)‖² ≤ C · commLowerEnergy φ`, uniformly in `δ > 0`. -/
private lemma dbar_comm_smooth {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ U)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {ε r_prev r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hrp0 : 0 ≤ r_prev) (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ φ : PQForm n p q, φ ∈ SmoothDomQ S p q →
      S.l2NormSq (S.weakDbar (TangentialBesselOp.locFormTanBessel S sys r δ m χ φ) -
          TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.weakDbar φ)) ≤
        C * commLowerEnergy S sys ε r_prev δ m χ₁ φ := by
  obtain ⟨C, hC0, hC⟩ := dbar_comm_smooth_classical S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs
    hχ_sub hχ₁_cd hχ₁_cs hχ₁_sub hχ_eq hε0 hε1 hrp0 hr_lo hr_hi m hm
  refine ⟨C, hC0, fun {δ} hδ φ hφ => ?_⟩
  have hrp : r_prev ≤ (2 * m : ℝ) := by linarith
  obtain ⟨C1, -, hmem1, hlin1⟩ := locFormTanBessel_l2_package (p := p) (q := q + 1) S sys hU
    hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ
  obtain ⟨CE1, -, hE1le, hE1tri⟩ := tanRegEnergy_fixedDelta_l2 (p := p) (q := q + 1) S sys hU
    hU_sub hχ₁_cd hχ₁_cs hχ₁_sub r_prev m hrp hδ
  obtain ⟨CE2, -, hE2le, hE2tri⟩ := tanRegEnergy_fixedDelta_l2 (p := p) (q := q - 1) S sys hU
    hU_sub hχ₁_cd hχ₁_cs hχ₁_sub r_prev m hrp hδ
  obtain ⟨hφdom, hwd, hds⟩ :=
    BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ S hp hqn hφ.1 hφ.2
  have hTφ := locFormTanBessel_mem_smoothDomQ S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m
    hm hφ
  obtain ⟨-, hTwd, -⟩ :=
    BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ S hp hqn hTφ.1 hTφ.2
  obtain ⟨-, hwdL2, hdsL2⟩ := memL2Form_weakDbar_of_domQ hφdom
  have e1 := weakDbar_eq_ae_of_isWeakDbar hTwd
  have e2 := weakDbar_eq_ae_of_isWeakDbar hwd
  have e4 := dbarStar_eq_ae_of_isDbarStar hds
  have hdbL2 : C83.W9.MemL2Form S (S.dbar φ) := memL2Form_congr_ae e2 hwdL2
  have hvtL2 : C83.W9.MemL2Form S (S.vartheta φ) := memL2Form_congr_ae e4 hdsL2
  have e3 := k2_congr_ae_of_package hmem1 hlin1 hwdL2 hdbL2 e2
  have e5 : S.weakDbar (TangentialBesselOp.locFormTanBessel S sys r δ m χ φ) -
      TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.weakDbar φ) =ᵐ[S.dVg.restrict S.Ω]
      S.dbar (TangentialBesselOp.locFormTanBessel S sys r δ m χ φ) -
        TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.dbar φ) := by
    filter_upwards [e1, e3] with z hz1 hz3
    simp only [Pi.sub_apply, hz1, hz3]
  have hE1 : tanRegEnergy S sys r_prev δ m χ₁ (S.weakDbar φ) =
      tanRegEnergy S sys r_prev δ m χ₁ (S.dbar φ) :=
    k2_energy_congr_ae (fun v => tanRegEnergy_nonneg S sys _ δ m χ₁ v) hE1le hE1tri hwdL2 hdbL2 e2
  have hE2 : tanRegEnergy S sys r_prev δ m χ₁ (S.dbarStar φ) =
      tanRegEnergy S sys r_prev δ m χ₁ (S.vartheta φ) :=
    k2_energy_congr_ae (fun v => tanRegEnergy_nonneg S sys _ δ m χ₁ v) hE2le hE2tri hdsL2 hvtL2 e4
  rw [l2NormSq_congr_ae e5]
  refine (hC hδ φ hφ).trans ?_
  unfold commLowerEnergy tanRegDbarEnergy tanRegDbarStarEnergy
  rw [hE1, hE2]
  have := Q1Diag_nonneg S φ
  nlinarith

/-! ### Step 2: density at fixed `δ` -/

/-- Abstract closure step: a commutator bound on `SmoothDomQ` passes to `InSmoothH1Closure` for
`L²`-bounded, a.e.-linear `T₀`, `T₁` and an energy `E` that is continuous along `Q₁`-convergence
and `Q₁`-bounded. -/
private lemma dbar_comm_closure_abstract {n p q : ℕ} {S : C83.W9.Setting n}
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (T₀ : PQForm n p q → PQForm n p q) (T₁ : PQForm n p (q + 1) → PQForm n p (q + 1))
    {C0 C1 : ℝ}
    (hmem0 : ∀ u : PQForm n p q, C83.W9.MemL2Form S u →
      C83.W9.MemL2Form S (T₀ u) ∧ S.l2NormSq (T₀ u) ≤ C0 * S.l2NormSq u)
    (hlin0 : ∀ u v : PQForm n p q, C83.W9.MemL2Form S u → C83.W9.MemL2Form S v →
      T₀ (u - v) =ᵐ[S.dVg.restrict S.Ω] T₀ u - T₀ v)
    (hmem1 : ∀ u : PQForm n p (q + 1), C83.W9.MemL2Form S u →
      C83.W9.MemL2Form S (T₁ u) ∧ S.l2NormSq (T₁ u) ≤ C1 * S.l2NormSq u)
    (hlin1 : ∀ u v : PQForm n p (q + 1), C83.W9.MemL2Form S u → C83.W9.MemL2Form S v →
      T₁ (u - v) =ᵐ[S.dVg.restrict S.Ω] T₁ u - T₁ v)
    (hT₀dom : ∀ φ ∈ SmoothDomQ S p q, T₀ φ ∈ C83.W9.DomDbar S p q)
    (E : PQForm n p q → ℝ)
    (hEcont : ∀ (φ : ℕ → PQForm n p q) (u : PQForm n p q), (∀ k, φ k ∈ C83.W9.DomQ S p q) →
      u ∈ C83.W9.DomQ S p q →
      Filter.Tendsto (fun k => S.Q1Diag (φ k - u)) Filter.atTop (𝓝 0) →
      Filter.Tendsto (fun k => E (φ k)) Filter.atTop (𝓝 (E u)))
    (hEsmall : ∃ CE : ℝ, 0 ≤ CE ∧ ∀ ψ ∈ C83.W9.DomQ S p q, E ψ ≤ CE * S.Q1Diag ψ)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hsm : ∀ φ ∈ SmoothDomQ S p q,
      S.l2NormSq (S.weakDbar (T₀ φ) - T₁ (S.weakDbar φ)) ≤ C * E φ)
    {u : PQForm n p q} (hu : InSmoothH1Closure S p q u) :
    S.l2NormSq (S.weakDbar (T₀ u) - T₁ (S.weakDbar u)) ≤ C * E u := by
  classical
  obtain ⟨hudom, -, φ, hφ, hφu⟩ := hu
  obtain ⟨CE, hCE0, hCE⟩ := hEsmall
  have hφdom : ∀ k, φ k ∈ C83.W9.DomQ S p q := fun k => smoothDomQ_subset_domQ hp hqn (hφ k)
  obtain ⟨huL2, hwduL2, -⟩ := memL2Form_weakDbar_of_domQ hudom
  have hφL2 := fun k => memL2Form_weakDbar_of_domQ (hφdom k)
  have hdomd : ∀ k, φ k - u ∈ C83.W9.DomQ S p q := fun k => mem_domQ_sub hq1 (hφdom k) hudom
  have he : Filter.Tendsto (fun k => S.Q1Diag (φ k - u)) Filter.atTop (𝓝 0) :=
    squeeze_zero (fun k => Q1Diag_nonneg _ _)
      (fun k => le_add_of_nonneg_right (gradL2NormSq_nonneg _ _)) hφu
  have hL0 : Filter.Tendsto (fun k => S.l2NormSq (φ k - u)) Filter.atTop (𝓝 0) :=
    squeeze_zero (fun k => S.l2NormSq_nonneg _) (fun k => l2NormSq_le_Q1Diag S _) he
  have hL1 : Filter.Tendsto (fun k => S.l2NormSq (S.weakDbar (φ k) - S.weakDbar u))
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun k => S.l2NormSq_nonneg _) (fun k => ?_) he
    rw [← l2NormSq_congr_ae (weakDbar_sub_ae (hφdom k).1 hudom.1)]
    unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
    linarith [S.l2NormSq_nonneg (S.dbarStar (φ k - u)), S.l2NormSq_nonneg (φ k - u)]
  have hA : ∀ k, C83.W9.IsWeakDbar S (T₀ (φ k)) (S.weakDbar (T₀ (φ k))) := fun k =>
    S.weakDbar_spec (hT₀dom _ (hφ k))
  have hAL2 : ∀ k, C83.W9.MemL2Form S (S.weakDbar (T₀ (φ k))) := fun k => (hA k).2.1
  have hBL2 : ∀ k, C83.W9.MemL2Form S (T₁ (S.weakDbar (φ k))) := fun k =>
    (hmem1 _ (hφL2 k).2.1).1
  have hDL2 : ∀ k, C83.W9.MemL2Form S (S.weakDbar (T₀ (φ k)) - T₁ (S.weakDbar (φ k))) :=
    fun k => Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub (hAL2 k) (hBL2 k)
  -- `[∂̄, T] φ_k - [∂̄, T] φ_j = [∂̄, T] (φ_k - φ_j)` a.e.
  have hDdiff : ∀ k j, S.l2NormSq
      ((S.weakDbar (T₀ (φ k)) - T₁ (S.weakDbar (φ k))) -
        (S.weakDbar (T₀ (φ j)) - T₁ (S.weakDbar (φ j)))) ≤ C * E (φ k - φ j) := by
    intro k j
    have hψ : φ k - φ j ∈ SmoothDomQ S p q := smoothDomQ_sub (hφ k) (hφ j)
    have hψdom := smoothDomQ_subset_domQ hp hqn hψ
    have h1 : S.weakDbar (T₀ (φ k - φ j)) =ᵐ[S.dVg.restrict S.Ω]
        S.weakDbar (T₀ (φ k)) - S.weakDbar (T₀ (φ j)) :=
      (weakDbar_congr_ae (hlin0 _ _ (hφL2 k).1 (hφL2 j).1) (hT₀dom _ hψ)).trans
        (weakDbar_sub_ae (hT₀dom _ (hφ k)) (hT₀dom _ (hφ j)))
    have h2 : T₁ (S.weakDbar (φ k - φ j)) =ᵐ[S.dVg.restrict S.Ω]
        T₁ (S.weakDbar (φ k)) - T₁ (S.weakDbar (φ j)) :=
      (k2_congr_ae_of_package hmem1 hlin1 (memL2Form_weakDbar_of_domQ hψdom).2.1
        (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub (hφL2 k).2.1
          (hφL2 j).2.1) (weakDbar_sub_ae (hφdom k).1 (hφdom j).1)).trans
        (hlin1 _ _ (hφL2 k).2.1 (hφL2 j).2.1)
    have h3 : S.weakDbar (T₀ (φ k - φ j)) - T₁ (S.weakDbar (φ k - φ j)) =ᵐ[S.dVg.restrict S.Ω]
        (S.weakDbar (T₀ (φ k)) - T₁ (S.weakDbar (φ k))) -
          (S.weakDbar (T₀ (φ j)) - T₁ (S.weakDbar (φ j))) := by
      filter_upwards [h1, h2] with z hz1 hz2
      simp only [Pi.sub_apply] at hz1 hz2 ⊢
      rw [hz1, hz2]
      abel
    rw [← l2NormSq_congr_ae h3]
    exact hsm _ hψ
  have hEcau : ∀ k j, E (φ k - φ j) ≤
      CE * (2 * S.Q1Diag (φ k - u) + 2 * S.Q1Diag (φ j - u)) := by
    intro k j
    refine (hCE _ (mem_domQ_sub hq1 (hφdom k) (hφdom j))).trans
      (mul_le_mul_of_nonneg_left ?_ hCE0)
    have hsplit : φ k - φ j = (φ k - u) - (φ j - u) := by abel
    rw [hsplit]
    exact k2_Q1Diag_sub_le hq1 (hdomd k) (hdomd j)
  have hcau : ∀ e > 0, ∃ N, ∀ k ≥ N, ∀ j ≥ N, S.l2NormSq
      ((S.weakDbar (T₀ (φ k)) - T₁ (S.weakDbar (φ k))) -
        (S.weakDbar (T₀ (φ j)) - T₁ (S.weakDbar (φ j)))) < e := by
    intro e he'
    have hpos : 0 < C * CE + 1 := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp he) (e / (4 * (C * CE + 1))) (by positivity)
    refine ⟨N, fun k hk j hj => ?_⟩
    have hk' := hN k hk
    have hj' := hN j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Q1Diag_nonneg _ _)] at hk' hj'
    have h5 : 2 * S.Q1Diag (φ k - u) + 2 * S.Q1Diag (φ j - u) < e / (C * CE + 1) := by
      have h6 : e / (C * CE + 1) = 4 * (e / (4 * (C * CE + 1))) := by field_simp
      linarith
    have h4 := (lt_div_iff₀ hpos).mp h5
    have h7 : C * (CE * (2 * S.Q1Diag (φ k - u) + 2 * S.Q1Diag (φ j - u))) =
        (2 * S.Q1Diag (φ k - u) + 2 * S.Q1Diag (φ j - u)) * (C * CE + 1) -
          (2 * S.Q1Diag (φ k - u) + 2 * S.Q1Diag (φ j - u)) := by ring
    have hs0 : 0 ≤ 2 * S.Q1Diag (φ k - u) + 2 * S.Q1Diag (φ j - u) := by
      linarith [Q1Diag_nonneg S (φ k - u), Q1Diag_nonneg S (φ j - u)]
    calc _ ≤ C * E (φ k - φ j) := hDdiff k j
      _ ≤ C * (CE * (2 * S.Q1Diag (φ k - u) + 2 * S.Q1Diag (φ j - u))) :=
        mul_le_mul_of_nonneg_left (hEcau k j) hC0
      _ < e := by rw [h7]; linarith
  obtain ⟨Dinf, hDinfL2, hDinft⟩ := k2_l2_cauchy_limit
    (f := fun k => S.weakDbar (T₀ (φ k)) - T₁ (S.weakDbar (φ k))) hDL2 hcau
  -- `T₁ ∂̄ φ_k → T₁ ∂̄ u` and `T₀ φ_k → T₀ u` in `L²`.
  have hBinfL2 := (hmem1 _ hwduL2).1
  have hBt : Filter.Tendsto (fun k => S.l2NormSq (T₁ (S.weakDbar (φ k)) - T₁ (S.weakDbar u)))
      Filter.atTop (𝓝 0) := by
    have hlim := hL1.const_mul C1
    rw [mul_zero] at hlim
    refine squeeze_zero (fun k => S.l2NormSq_nonneg _) (fun k => ?_) hlim
    rw [← l2NormSq_congr_ae (hlin1 _ _ (hφL2 k).2.1 hwduL2)]
    exact (hmem1 _ (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub
      (hφL2 k).2.1 hwduL2)).2
  have hT0t : Filter.Tendsto (fun k => S.l2NormSq (T₀ (φ k) - T₀ u)) Filter.atTop (𝓝 0) := by
    have hlim := hL0.const_mul C0
    rw [mul_zero] at hlim
    refine squeeze_zero (fun k => S.l2NormSq_nonneg _) (fun k => ?_) hlim
    rw [← l2NormSq_congr_ae (hlin0 _ _ (hφL2 k).1 huL2)]
    exact (hmem0 _ (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub
      (hφL2 k).1 huL2)).2
  -- `∂̄ (T₀ φ_k) → Dinf + T₁ ∂̄ u` in `L²`.
  have hG : C83.W9.MemL2Form S (Dinf + T₁ (S.weakDbar u)) :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_add hDinfL2 hBinfL2
  have hAt : Filter.Tendsto
      (fun k => S.l2NormSq (S.weakDbar (T₀ (φ k)) - (Dinf + T₁ (S.weakDbar u))))
      Filter.atTop (𝓝 0) := by
    have hlim := (hDinft.const_mul 2).add (hBt.const_mul 2)
    rw [mul_zero, add_zero] at hlim
    refine squeeze_zero (fun k => S.l2NormSq_nonneg _) (fun k => ?_) hlim
    have heq : S.weakDbar (T₀ (φ k)) - (Dinf + T₁ (S.weakDbar u)) =
        ((S.weakDbar (T₀ (φ k)) - T₁ (S.weakDbar (φ k))) - Dinf) +
          (T₁ (S.weakDbar (φ k)) - T₁ (S.weakDbar u)) := by abel
    rw [heq]
    exact l2NormSq_add_le
      (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub (hDL2 k) hDinfL2)
      (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub (hBL2 k) hBinfL2)
  have hdbG : C83.W9.IsWeakDbar S (T₀ u) (Dinf + T₁ (S.weakDbar u)) :=
    isWeakDbar_tendsto hA (hmem0 u huL2).1 hG (k2_sqrt_tendsto_zero hT0t)
      (k2_sqrt_tendsto_zero hAt)
  have hfin : S.weakDbar (T₀ u) - T₁ (S.weakDbar u) =ᵐ[S.dVg.restrict S.Ω] Dinf := by
    filter_upwards [weakDbar_eq_ae_of_isWeakDbar hdbG] with z hz
    simp only [Pi.sub_apply, hz, Pi.add_apply, add_sub_cancel_right]
  rw [l2NormSq_congr_ae hfin]
  exact le_of_tendsto_of_tendsto' (k2_l2NormSq_tendsto_of_tendsto hDL2 hDinfL2 hDinft)
    ((hEcont φ u hφdom hudom he).const_mul C) (fun k => hsm _ (hφ k))

/-- The energy `commLowerEnergy` at fixed `δ`: continuous along `Q₁`-convergence in `DomQ` and
bounded by `Q₁`. -/
private lemma commLowerEnergy_fixedDelta {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hq1 : 1 ≤ q)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ₁ : Cn n → ℝ} (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁)
    (hχ₁_sub : tsupport χ₁ ⊆ U) {ε r_prev : ℝ} (m : ℕ)
    (hre : r_prev + ε ≤ (2 * m : ℝ)) (hrp : r_prev ≤ (2 * m : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    (∀ (φ : ℕ → PQForm n p q) (u : PQForm n p q), (∀ k, φ k ∈ C83.W9.DomQ S p q) →
      u ∈ C83.W9.DomQ S p q →
      Filter.Tendsto (fun k => S.Q1Diag (φ k - u)) Filter.atTop (𝓝 0) →
      Filter.Tendsto (fun k => commLowerEnergy S sys ε r_prev δ m χ₁ (φ k)) Filter.atTop
        (𝓝 (commLowerEnergy S sys ε r_prev δ m χ₁ u))) ∧
    (∃ CE : ℝ, 0 ≤ CE ∧ ∀ ψ ∈ C83.W9.DomQ S p q,
      commLowerEnergy S sys ε r_prev δ m χ₁ ψ ≤ CE * S.Q1Diag ψ) := by
  obtain ⟨CE0, hCE00, hE0le, hE0tri⟩ := tanRegEnergy_fixedDelta_l2 (p := p) (q := q) S sys hU
    hU_sub hχ₁_cd hχ₁_cs hχ₁_sub (r_prev + ε) m hre hδ
  obtain ⟨CE1, hCE10, hE1le, hE1tri⟩ := tanRegEnergy_fixedDelta_l2 (p := p) (q := q + 1) S sys hU
    hU_sub hχ₁_cd hχ₁_cs hχ₁_sub r_prev m hrp hδ
  obtain ⟨CE2, hCE20, hE2le, hE2tri⟩ := tanRegEnergy_fixedDelta_l2 (p := p) (q := q - 1) S sys hU
    hU_sub hχ₁_cd hχ₁_cs hχ₁_sub r_prev m hrp hδ
  refine ⟨fun φ u hφdom hudom he => ?_, ⟨CE0 + CE1 + CE2 + 1, by positivity, fun ψ hψ => ?_⟩⟩
  · obtain ⟨huL2, hwduL2, hdsuL2⟩ := memL2Form_weakDbar_of_domQ hudom
    have hφL2 := fun k => memL2Form_weakDbar_of_domQ (hφdom k)
    have hL0 : Filter.Tendsto (fun k => S.l2NormSq (φ k - u)) Filter.atTop (𝓝 0) :=
      squeeze_zero (fun k => S.l2NormSq_nonneg _) (fun k => l2NormSq_le_Q1Diag S _) he
    have hL1 : Filter.Tendsto (fun k => S.l2NormSq (S.weakDbar (φ k) - S.weakDbar u))
        Filter.atTop (𝓝 0) := by
      refine squeeze_zero (fun k => S.l2NormSq_nonneg _) (fun k => ?_) he
      rw [← l2NormSq_congr_ae (weakDbar_sub_ae (hφdom k).1 hudom.1)]
      unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
      linarith [S.l2NormSq_nonneg (S.dbarStar (φ k - u)), S.l2NormSq_nonneg (φ k - u)]
    have hL2 : Filter.Tendsto (fun k => S.l2NormSq (S.dbarStar (φ k) - S.dbarStar u))
        Filter.atTop (𝓝 0) := by
      refine squeeze_zero (fun k => S.l2NormSq_nonneg _) (fun k => ?_) he
      rw [← l2NormSq_congr_ae (dbarStar_sub_ae hq1 (hφdom k).2 hudom.2)]
      unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
      linarith [S.l2NormSq_nonneg (S.weakDbar (φ k - u)), S.l2NormSq_nonneg (φ k - u)]
    have hEc0 := k2_energy_tendsto (fun v => tanRegEnergy_nonneg S sys _ δ m χ₁ v) hE0le hE0tri
      (fun k => (hφL2 k).1) huL2 hL0
    have hEc1 := k2_energy_tendsto (fun v => tanRegEnergy_nonneg S sys _ δ m χ₁ v) hE1le hE1tri
      (fun k => (hφL2 k).2.1) hwduL2 hL1
    have hEc2 := k2_energy_tendsto (fun v => tanRegEnergy_nonneg S sys _ δ m χ₁ v) hE2le hE2tri
      (fun k => (hφL2 k).2.2) hdsuL2 hL2
    have hQc : Filter.Tendsto (fun k => S.Q1Diag (φ k)) Filter.atTop (𝓝 (S.Q1Diag u)) := by
      have h := ((k2_l2NormSq_tendsto_of_tendsto (fun k => (hφL2 k).2.1) hwduL2 hL1).add
        (k2_l2NormSq_tendsto_of_tendsto (fun k => (hφL2 k).2.2) hdsuL2 hL2)).add
        (k2_l2NormSq_tendsto_of_tendsto (fun k => (hφL2 k).1) huL2 hL0)
      unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
      exact h
    unfold commLowerEnergy tanRegDbarEnergy tanRegDbarStarEnergy
    exact ((hEc0.add hEc1).add hEc2).add hQc
  · obtain ⟨h0, h1, h2⟩ := memL2Form_weakDbar_of_domQ hψ
    have a0 := hE0le ψ h0
    have a1 := hE1le _ h1
    have a2 := hE2le _ h2
    have hQ : S.Q1Diag ψ = S.l2NormSq (S.weakDbar ψ) + S.l2NormSq (S.dbarStar ψ) +
        S.l2NormSq ψ := by
      unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
      rfl
    have b0 := mul_le_mul_of_nonneg_left (show S.l2NormSq ψ ≤ S.Q1Diag ψ by
      rw [hQ]; linarith [S.l2NormSq_nonneg (S.weakDbar ψ), S.l2NormSq_nonneg (S.dbarStar ψ)])
      hCE00
    have b1 := mul_le_mul_of_nonneg_left (show S.l2NormSq (S.weakDbar ψ) ≤ S.Q1Diag ψ by
      rw [hQ]; linarith [S.l2NormSq_nonneg ψ, S.l2NormSq_nonneg (S.dbarStar ψ)]) hCE10
    have b2 := mul_le_mul_of_nonneg_left (show S.l2NormSq (S.dbarStar ψ) ≤ S.Q1Diag ψ by
      rw [hQ]; linarith [S.l2NormSq_nonneg ψ, S.l2NormSq_nonneg (S.weakDbar ψ)]) hCE20
    unfold commLowerEnergy tanRegDbarEnergy tanRegDbarStarEnergy
    nlinarith

/-- (K2) `[∂̄, T]` commutator, uniformly in `δ > 0`: `‖∂̄(T u) - T(∂̄ u)‖² ≤ C · commLowerEnergy u`.
The commutator consists of cutoff derivatives (tangential order `r ≤ r_prev + ε`), tangential
derivatives at order `r - 1`, and the normal derivative at tangential order `r - 1 ≤ r_prev`,
recovered (non-characteristic boundary) from `∂̄ u`, `∂̄* u` at level `r_prev`. -/
theorem dbar_locFormTanBessel_commutator {n p q : ℕ} (S : C83.W9.Setting n)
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
      S.l2NormSq (S.weakDbar (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) -
          TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.weakDbar u)) ≤
        C * commLowerEnergy S sys ε r_prev δ m χ₁ u := by
  obtain ⟨C, hC0, hCsm⟩ := dbar_comm_smooth S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub
    hχ₁_cd hχ₁_cs hχ₁_sub hχ_eq hε0 hε1 hrp0 hr_lo hr_hi m hm
  refine ⟨C, hC0, fun {δ} hδ u hu => ?_⟩
  have hre : r_prev + ε ≤ (2 * m : ℝ) := by linarith
  have hrp : r_prev ≤ (2 * m : ℝ) := by linarith
  obtain ⟨C0, -, hmem0, hlin0⟩ := locFormTanBessel_l2_package (p := p) (q := q) S sys hU hU_sub
    hχ_cd hχ_cs hχ_sub r m hm hδ
  obtain ⟨C1, -, hmem1, hlin1⟩ := locFormTanBessel_l2_package (p := p) (q := q + 1) S sys hU
    hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ
  obtain ⟨hEcont, hEsmall⟩ := commLowerEnergy_fixedDelta (p := p) (q := q) S sys hq1 hU hU_sub
    hχ₁_cd hχ₁_cs hχ₁_sub m hre hrp hδ
  exact dbar_comm_closure_abstract hp hq1 hqn
    (TangentialBesselOp.locFormTanBessel S sys r δ m χ)
    (TangentialBesselOp.locFormTanBessel S sys r δ m χ) hmem0 hlin0 hmem1 hlin1
    (fun φ hφ => (smoothDomQ_subset_domQ hp hqn
      (locFormTanBessel_mem_smoothDomQ S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm
        hφ)).1)
    (commLowerEnergy S sys ε r_prev δ m χ₁) hEcont hEsmall hC0.le
    (fun φ hφ => hCsm hδ φ hφ) hu

end DbarCommutatorK2

end Catlin.Standard.FourierSobolev.KN.RegularizeElliptic
